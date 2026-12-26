#!/usr/bin/env python3
"""pg: the command line of ai-proof-navigator, a proof route graph for Lean 4 projects.

Stores an AND/OR hypergraph of propositions (nodes) and proof steps (edges),
keeps per-item beliefs (truth probability and per-attempt provability),
audits status against the Lean kernel, and recommends the next action by the
expected gain in P(root proved) per unit cost.

Standard library only. Python >= 3.9.
"""
from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path

VERSION = "0.3.1"
SKILL_DIR = Path(__file__).resolve().parent.parent
GLOBAL_HOME = Path(os.environ.get("PG_HOME", Path.home() / ".claude" / "ai-proof-navigator"))
STANDARD_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
BINS = [0.05, 0.15, 0.3, 0.5, 0.7, 0.85, 0.95]
DENYLIST = ["skipKernelTC", "implemented_by", "@[extern", "unsafe def", "unsafe abbrev"]

DEFAULT_CONFIG = {
    "H": 3,                    # attempts per node assumed when computing P_v(H) if no budget is set
    "budget": None,            # total budget in standard attempts; enables budget-aware horizons (pg budget --set)
    "H_max": 10,               # cap on budget-aware horizons
    "bh_expand_fixed": False,  # True = EXPAND items use fixed-H importance; lost 0.65pp in the 0.2 check (references/scoring.md §9)
    "n0": 2.0,                 # prior strength (pseudo attempts) for provability
    "w": 0.5,                  # weight on raw confidence before calibration data exist
    "base_prove": 0.3,         # [assumption] base rate: one attempt proves a true lemma
    "base_true": 0.7,          # [assumption] base rate: a proposed lemma is true
    "tau_conc": 6.0,           # Beta concentration for Thompson-sampling tau
    "test_catch": 0.5,         # [assumption] P(small-case test catches a false statement)
    "p_exp": 0.2,              # [assumption] prior success of an unproposed decomposition
    "delta": 0.7,              # decay per previous EXPAND on the same node
    "c_expand": 2.0,           # cost of EXPAND plus follow-up work, in standard attempts
    "c_formalize": 0.3,        # extra cost to formalize an informal node
    "glue_default": 0.8,       # default raw confidence that a sketched glue step is valid
    "mc_worlds": 4096,
    "plans_k": 8,
    "fail_limit": 3,           # failures on a node before EXPAND/TEST is forced
    "bottleneck_I": 0.8,
    "bottleneck_P": 0.2,
    "hard_cap": 0.01,          # [assumption] cap on P(prove within the horizon) of an item as hard as an open root
    "optimistic_P": 0.2,       # [assumption] P(root) above this raises OPTIMISTIC when the root is an open problem
    "allowed_axioms": STANDARD_AXIOMS,
    "default_imports": ["Mathlib"],
    "build_timeout": 1800,
}


# ---------------------------------------------------------------- utilities

def now() -> str:
    return _dt.datetime.now().isoformat(timespec="seconds")


def die(msg: str, code: int = 1):
    print(f"pg: error: {msg}", file=sys.stderr)
    sys.exit(code)


def logit(p: float) -> float:
    p = min(max(p, 1e-6), 1 - 1e-6)
    return math.log(p / (1 - p))


def sigmoid(x: float) -> float:
    if x >= 0:
        return 1 / (1 + math.exp(-x))
    z = math.exp(x)  # avoids overflow for very negative x
    return z / (1 + z)


def lbeta(a: float, b: float) -> float:
    return math.lgamma(a) + math.lgamma(b) - math.lgamma(a + b)


def snap_bin(s: float) -> float:
    return min(BINS, key=lambda b: abs(b - s))


# ---------------------------------------------------------------- storage

class Graph:
    """In-memory view of proofgraph/graph.json."""

    def __init__(self, path: Path, data: dict):
        self.path = path
        self.d = data

    # -- io
    @classmethod
    def find(cls, start: Path | None = None) -> "Graph":
        p = (start or Path.cwd()).resolve()
        for q in [p, *p.parents]:
            f = q / "proofgraph" / "graph.json"
            if f.exists():
                return cls.load(f)
        die("no proofgraph/graph.json found here or in any parent; run `pg init` first")

    @classmethod
    def load(cls, f: Path) -> "Graph":
        data = json.loads(f.read_text(encoding="utf-8"))
        cfg = dict(DEFAULT_CONFIG)
        cfg.update(data.get("config", {}))
        data["config"] = cfg
        return cls(f, data)

    def save(self):
        tmp = self.path.with_suffix(".json.tmp")
        tmp.write_text(json.dumps(self.d, ensure_ascii=False, indent=1), encoding="utf-8")
        tmp.replace(self.path)

    # -- accessors
    @property
    def cfg(self) -> dict:
        return self.d["config"]

    @property
    def nodes(self) -> dict:
        return self.d["nodes"]

    @property
    def edges(self) -> dict:
        return self.d["edges"]

    @property
    def root(self) -> str:
        return self.d["root"]

    @property
    def pgdir(self) -> Path:
        return self.path.parent

    @property
    def lean_root(self) -> Path:
        return (self.pgdir / self.d["project"]["lean_root"]).resolve()

    def item(self, iid: str) -> dict:
        if iid in self.nodes:
            return self.nodes[iid]
        if iid in self.edges:
            return self.edges[iid]
        die(f"unknown node or edge: {iid}")

    def next_id(self, prefix: str) -> str:
        pool = self.nodes if prefix == "N" else self.edges
        k = 0
        while f"{prefix}{k}" in pool:
            k += 1
        return f"{prefix}{k}"

    def module_path(self, module: str) -> Path:
        return self.lean_root / (module.replace(".", "/") + ".lean")


# ---------------------------------------------------------------- calibration

ACCEPTED_FIT_METHODS: set = set()  # none yet; a joint censored-likelihood fit (true vs provable) is planned


def calib_params() -> dict:
    f = GLOBAL_HOME / "calibration_fit.json"
    if f.exists():
        try:
            return json.loads(f.read_text())
        except Exception:
            return {}
    return {}


def calibrate(s: float, kind: str, cfg: dict) -> float:
    """Map a raw elicited confidence to a probability.

    Only fits made by an accepted method are applied.  The v0.1 Platt fit (attempt success on s_prove) is
    ignored: it pools attempts on false lemmas and repeated attempts on hard ones into q and then gets
    multiplied by tau again, which cost about 4pp in simulation (references/algorithm_exploration.md)."""
    fit = calib_params().get(kind)
    if fit and fit.get("method") in ACCEPTED_FIT_METHODS and fit.get("n", 0) >= 30:
        return sigmoid(fit["a"] * logit(s) + fit["c"])
    base = cfg["base_prove"] if kind == "prove" else cfg["base_true"]
    return cfg["w"] * s + (1 - cfg["w"]) * base


def new_belief(s_true: float, s_prove: float, cfg: dict) -> dict:
    s_true, s_prove = snap_bin(s_true), snap_bin(s_prove)
    tau0 = calibrate(s_true, "true", cfg)
    p0 = calibrate(s_prove, "prove", cfg)
    return {"s_true": s_true, "s_prove": s_prove, "tau0": tau0,
            "a0": cfg["n0"] * p0, "b0": cfg["n0"] * (1 - p0),
            "k": 0.0, "tests": 0, "critic": []}


def tau_post(b: dict, cfg: dict) -> float:
    """P(statement true | failures, passed tests)."""
    if b.get("refuted"):
        return 0.0
    odds = b["tau0"] / max(1e-9, 1 - b["tau0"])
    odds *= (1 / (1 - cfg["test_catch"])) ** b.get("tests", 0)
    if b["k"] > 0:
        odds *= math.exp(lbeta(b["a0"], b["b0"] + b["k"]) - lbeta(b["a0"], b["b0"]))
    return odds / (1 + odds)


def q_mean(b: dict) -> float:
    return b["a0"] / (b["a0"] + b["b0"] + b["k"])


def p_attempt(b: dict, cfg: dict) -> float:
    return tau_post(b, cfg) * q_mean(b)


def p_horizon(b: dict, cfg: dict, H: int | None = None) -> float:
    a, bb = b["a0"], b["b0"] + b["k"]
    H = cfg["H"] if H is None else H
    return tau_post(b, cfg) * (1 - math.exp(lbeta(a, bb + H) - lbeta(a, bb)))


def sample_p(b: dict, cfg: dict, rng: random.Random) -> float:
    t = tau_post(b, cfg)
    if t <= 0:
        return 0.0
    m = cfg["tau_conc"]
    tt = rng.betavariate(max(1e-3, m * t), max(1e-3, m * (1 - t))) if t < 1 else 1.0
    q = rng.betavariate(b["a0"], b["b0"] + b["k"])
    return tt * q


# ---------------------------------------------------------------- graph semantics

OPEN_STATES = {"open", "informal", "external"}


ORIGINS = ("literature", "local", "mathlib")
ORIGIN_WORDS = {"literature": "literature", "field": "literature", "published": "literature", "业内": "literature", "文献": "literature",
                "local": "local", "本地": "local", "mathlib": "mathlib", "library": "mathlib", "库": "mathlib"}
HARD_WHY = {"root": ("the root is an open problem", "根是公开难题"),
            "open": ("it is an open problem itself", "它本身是公开难题"),
            "equivalent": ("declared equivalent to the root", "判定为等价于根"),
            "stronger": ("declared stronger than the root", "判定为强于根"),
            "implies": ("with verified glue it is all that is missing for the root", "胶水已验证，只差它就能推出根")}


def is_done(n: dict) -> bool:
    """Backed by Lean: audited here, or a named library theorem the audit has not objected to."""
    if n["status"] == "library":
        return bool(n.get("lean_decl")) and not n.get("lib_problem")
    return n["status"] == "proved"


def is_cited(n: dict) -> bool:
    """Established elsewhere (a published theorem, or a Lean proof in another project) but not audited here.

    Scoring takes it as given; Final.lean never does.  `library` without a declaration is how such results were
    entered before 0.3."""
    return n["status"] == "cited" or (n["status"] == "library" and not n.get("lean_decl"))


def origin_of(g: "Graph", v: str) -> str:
    """'problem' for the root, else where the statement comes from: literature, local or mathlib."""
    n = g.nodes[v]
    if v == g.root:
        return "problem"
    if n.get("origin"):
        return n["origin"]
    if is_cited(n) or n["status"] == "external" or n.get("kind") in ("external", "cited"):
        return "literature"
    return "mathlib" if n["status"] == "library" else "local"


def hard_items(g: "Graph") -> dict:
    """{item: reason} for the items that are as hard as an open root, or are open problems themselves.

    If the root is an open problem, whatever is alone sufficient for it is at least as hard.  This is taken from
    `--vs-root equivalent|stronger`, and derived for the last missing premise of a step whose glue Lean has verified."""
    out = {v: "open" for v, n in g.nodes.items() if v != g.root and n.get("open_problem")}
    declared = {v: n["vs_root"] for v, n in g.nodes.items() if n.get("vs_root") in ("equivalent", "stronger")}
    flag = g.nodes[g.root].get("open_problem")
    if flag is False or (flag is None and not declared):
        return out
    out.update(declared)
    out[g.root] = "root"
    given = derived_proved(g, cited=True)["proved"]
    stack, seen = [g.root], {g.root}
    while stack:
        v = stack.pop()
        for eid, e in g.edges.items():
            if e["head"] != v or not edge_usable(g, e):
                continue
            missing = [t for t in set(e["tails"]) if not given[t]]
            if e["glue_status"] != "verified":
                if not missing:
                    out.setdefault(eid, "implies")  # all premises are there, so this step is the whole problem
                continue
            if len(missing) == 1 and missing[0] not in seen:
                seen.add(missing[0])
                stack.append(missing[0])
                out.setdefault(missing[0], "implies")
    return out


ROOT_LEVEL = ("root", "equivalent", "stronger", "implies")  # reasons in hard_items: any one of these settles the root


def cap_info(g: "Graph") -> dict:
    """The cap in force and why it differs from the default, if it does."""
    v, note = g.cfg["hard_cap"], g.d.get("hard_cap_note") or {}
    changed = v != DEFAULT_CONFIG["hard_cap"]
    return {"value": v, "default": DEFAULT_CONFIG["hard_cap"], "changed": changed,
            "reason": note.get("reason", "") if changed and note.get("value") == v else ""}


def capped(g: "Graph", iid: str, p: float, hard: dict, per_try: bool = False) -> float:
    if iid not in hard:
        return p
    return min(p, g.cfg["hard_cap"] / (max(1, g.cfg["H"]) if per_try else 1))


def edge_usable(g: Graph, e: dict) -> bool:
    if e["glue_status"] == "broken":
        return False
    return all(g.nodes[t]["status"] not in ("refuted", "archived") for t in e["tails"])


def derived_proved(g: Graph, cited: bool = False) -> dict:
    """Deterministic least fixpoint: which nodes are proved given current Lean status.

    cited=True also takes cited results as given; that is for scoring only, never for Final.lean."""
    d = {v: is_done(n) or (cited and is_cited(n)) for v, n in g.nodes.items()}
    via = {}
    changed = True
    while changed:
        changed = False
        for eid, e in g.edges.items():
            if e["glue_status"] != "verified" or d[e["head"]]:
                continue
            if all(d[t] for t in e["tails"]):
                d[e["head"]] = True
                via[e["head"]] = eid
                changed = True
    return {"proved": d, "via": via}


def item_cost(g: Graph, iid: str) -> float:
    if iid.startswith("X:"):
        return g.cfg["c_expand"]
    it = g.item(iid)
    c = float(it.get("cost", 1.0))
    if it.get("status") == "informal":
        c += g.cfg["c_formalize"]
    return max(c, 1e-3)


def item_belief(g: Graph, iid: str) -> dict:
    return g.item(iid)["belief"]


def expand_prior(g: Graph, v: str, hard: dict | None = None) -> float:
    n = g.nodes[v]
    return capped(g, v, g.cfg["p_exp"] * g.cfg["delta"] ** n.get("n_expand", 0), hard_items(g) if hard is None else hard)


def cited_support(g: Graph) -> list:
    """Cited results that some usable route to the root rests on."""
    seen, stack, out = {g.root}, [g.root], []
    while stack:
        v = stack.pop()
        if is_cited(g.nodes[v]):
            out.append(v)
        for e in g.edges.values():
            if e["head"] == v and edge_usable(g, e):
                for t in e["tails"]:
                    if t not in seen:
                        seen.add(t)
                        stack.append(t)
    return sorted(out)


# ---------------------------------------------------------------- Monte Carlo

def _shared_bits(M: int, seed: int):
    """Draws for items that stand or fall together: one uniform number per world, used by all of them.

    P(at least one succeeds) is then the largest of their probabilities, however many there are.
    The numbers are stratified, so that a cap of 0.001 is not lost in sampling noise."""
    order = list(range(M))
    random.Random(f"root-level {seed}").shuffle(order)

    def bits(p: float) -> int:
        k = round(p * M)
        return int("".join("1" if u < k else "0" for u in order), 2)
    return bits


def _bern_bits(p: float, M: int, rng: random.Random) -> int:
    if p <= 0:
        return 0
    if p >= 1:
        return (1 << M) - 1
    r = rng.random
    return int("".join("1" if r() < p else "0" for _ in range(M)), 2)


def mc_analysis(g: Graph, with_expand: bool, seed: int = 0, importance: bool = True,
                H_of: dict | None = None) -> dict:
    """Estimate P(root) and Birnbaum importance with shared-node-correct sampling.

    H_of: optional per-node horizon (attempts) replacing cfg['H'] for open nodes."""
    M = int(g.cfg["mc_worlds"])
    ALL = (1 << M) - 1
    rng = random.Random(seed)
    base, glue = {}, {}
    open_items = []
    hard = hard_items(g)
    shared = _shared_bits(M, seed) if g.root in hard else None

    def draw(iid: str, p: float) -> int:
        # all items that settle an open root are one chance, not several: see references/scoring.md, section 2.5
        return shared(p) if shared and hard.get(iid) in ROOT_LEVEL else _bern_bits(p, M, rng)

    for v, n in g.nodes.items():
        st = n["status"]
        if is_done(n) or is_cited(n):
            base[v] = ALL
        elif st in ("refuted", "archived", "library"):
            base[v] = 0
        else:
            bits = draw(v, capped(g, v, p_horizon(n["belief"], g.cfg, (H_of or {}).get(v)), hard))
            if with_expand:
                bits |= draw(v, expand_prior(g, v, hard))
            base[v] = bits
            open_items.append(v)
    for eid, e in g.edges.items():
        if not edge_usable(g, e):
            glue[eid] = 0
        elif e["glue_status"] == "verified":
            glue[eid] = ALL
        else:
            glue[eid] = draw(eid, capped(g, eid, p_horizon(e["belief"], g.cfg), hard))
            open_items.append(eid)
    edges = [(e["head"], e["tails"], eid) for eid, e in g.edges.items() if glue[eid]]

    def fix(bv: dict, gv: dict) -> dict:
        d = dict(bv)
        changed = True
        it = 0
        while changed and it < len(d) + 2:
            changed = False
            it += 1
            for h, tails, eid in edges:
                val = gv[eid]
                for t in tails:
                    val &= d[t]
                    if not val:
                        break
                if val and (d[h] | val) != d[h]:
                    d[h] |= val
                    changed = True
        return d

    d = fix(base, glue)
    p_root = bin(d[g.root]).count("1") / M
    imp = {}
    if importance:
        for iid in open_items:
            if iid in base:
                hi = fix({**base, iid: ALL}, glue)[g.root]
                lo = fix({**base, iid: 0}, glue)[g.root]
            else:
                hi = fix(base, {**glue, iid: ALL})[g.root]
                lo = fix(base, {**glue, iid: 0})[g.root]
            imp[iid] = (bin(hi).count("1") - bin(lo).count("1")) / M
    return {"p_root": p_root, "importance": imp}


# ---------------------------------------------------------------- budget

def budget_state(g: Graph, remaining_override: float | None = None) -> dict:
    """Total budget, spent (sum of logged action costs) and remaining, in standard attempts."""
    spent = sum(float(r.get("cost") or 0.0) for r in g.d.get("attempts", []))
    total = g.cfg.get("budget")
    if remaining_override is not None:
        rem = float(remaining_override)
    elif total is not None:
        rem = float(total) - spent
    else:
        rem = None
    return {"budget": total, "spent": round(spent, 3), "remaining": None if rem is None else round(rem, 3)}


def budget_horizons(g: Graph, plans: list, cv: dict, remaining: float) -> dict:
    """H_v = floor((remaining - cost of the other items of v's cheapest plan) / c_v) + 1, clamped to [1, H_max].

    Replaces the fixed H: a node whose route cannot be finished within the budget gets a short horizon."""
    Hmax = int(g.cfg.get("H_max", 10))
    H = {}
    for v, n in g.nodes.items():
        if n["status"] not in OPEN_STATES:
            continue
        need = min((sum(cv.get(i, 0.0) for i in pl if i != v) for pl in plans if v in pl), default=0.0)
        c = cv.get(v, item_cost(g, v))
        H[v] = int(max(1, min(Hmax, math.floor(max(0.0, remaining - need) / max(c, 1e-3)) + 1)))
    return H


# ---------------------------------------------------------------- plans and selection

def plan_index(items, pv: dict, cv: dict):
    """Simon-Kadane index for a conjunctive plan: P / E[C] with fail-first order."""
    if not items:
        return math.inf, 1.0, 0.0, []
    order = sorted(items, key=lambda i: -(1 - pv[i]) / cv[i])
    P, EC, run = 1.0, 0.0, 1.0
    for i in order:
        EC += cv[i] * run
        run *= pv[i]
        P *= pv[i]
    return (P / EC if EC > 0 else math.inf), P, EC, order


def enumerate_plans(g: Graph, pv: dict, cv: dict, K: int, use_expand: bool = True):
    """Top-K minimal plans for the root under item probabilities pv.

    A plan is a frozenset of items: node ids (ATTEMPT/FORMALIZE), sketch edge ids
    (GLUE), and 'X:<node>' phantom items (EXPAND)."""
    dp = derived_proved(g, cited=True)["proved"]
    memo: dict = {}

    def best(v: str, stack: frozenset):
        if dp[v]:
            return [frozenset()]
        if v in memo:
            return memo[v]
        n = g.nodes[v]
        if n["status"] in ("refuted", "archived") or v in stack:
            return []
        cands = []
        if n["status"] in OPEN_STATES:
            cands.append(frozenset([v]))
        for eid, e in g.edges.items():
            if e["head"] != v or not edge_usable(g, e):
                continue
            partial = [frozenset([eid])] if e["glue_status"] != "verified" else [frozenset()]
            ok = True
            for t in e["tails"]:
                sub = best(t, stack | {v})
                if not sub:
                    ok = False
                    break
                merged = {a | b for a in partial for b in sub}
                partial = sorted(merged, key=lambda s: -plan_index(s, pv, cv)[0])[:K]
            if ok:
                cands.extend(partial)
        if use_expand and n["status"] in OPEN_STATES:
            cands.append(frozenset([f"X:{v}"]))
        res = sorted(set(cands), key=lambda s: -plan_index(s, pv, cv)[0])[:K]
        memo[v] = res
        return res

    return best(g.root, frozenset())


def item_probs(g: Graph, rng: random.Random | None):
    pv, cv = {}, {}
    hard = hard_items(g)
    for v, n in g.nodes.items():
        if n["status"] in OPEN_STATES:
            pv[v] = capped(g, v, sample_p(n["belief"], g.cfg, rng) if rng else p_attempt(n["belief"], g.cfg), hard, True)
            cv[v] = item_cost(g, v)
            x = f"X:{v}"
            pe = expand_prior(g, v, hard)
            pv[x] = (rng.betavariate(4 * pe, 4 * (1 - pe)) if rng and 0 < pe < 1 else pe)
            cv[x] = item_cost(g, x)
    for eid, e in g.edges.items():
        if e["glue_status"] == "sketch":
            pv[eid] = capped(g, eid, sample_p(e["belief"], g.cfg, rng) if rng else p_attempt(e["belief"], g.cfg), hard, True)
            cv[eid] = item_cost(g, eid)
    return pv, cv


def action_for(g: Graph, iid: str) -> str:
    if iid.startswith("X:"):
        return "EXPAND"
    if iid in g.edges:
        return "GLUE"
    return "FORMALIZE" if g.nodes[iid]["status"] == "informal" else "ATTEMPT"


def cheap_actions(g: Graph, active: set, imp: dict) -> list:
    out = []
    for v in active:
        if v.startswith("X:"):
            continue
        if v in g.edges:
            e = g.edges[v]
            if e["glue_status"] == "sketch" and not e.get("glue_tried"):
                out.append(("GLUE", v, "new sketched step: verify the glue theorem first"))
            continue
        n = g.nodes[v]
        if n["status"] not in OPEN_STATES:
            continue
        if not n.get("searched"):
            out.append(("SEARCH", v, "never searched: exact?/apply?/grind/Loogle/LeanSearch first"))
        elif n.get("testable") and n["belief"].get("tests", 0) == 0 and tau_post(n["belief"], g.cfg) < 0.97:
            out.append(("TEST", v, "testable and never tested: look for small counterexamples"))
    out.sort(key=lambda a: -imp.get(a[1], 0))
    return out


CHEAP_WHY_ZH = {"GLUE": "新的草图推导：先验证胶水定理", "SEARCH": "还没检索过：先试 exact?/apply?/grind/Loogle/LeanSearch",
                "TEST": "可测试但还没测过：先找小反例"}


def id_list(ids: list, k: int = 6) -> str:
    return ",".join(ids[:k]) + (f",…(+{len(ids) - k})" if len(ids) > k else "")


def alerts(g: Graph, imp: dict, active: set = frozenset(), p_root: float | None = None) -> list:
    """[(English, Chinese)]"""
    out = list(behind_alerts(g))
    hard = hard_items(g)
    root_hard = g.root in hard
    cap = cap_info(g)
    if hard and cap["changed"] and not cap["reason"]:
        out.append((f"CAP {cap['value']:g}: hard_cap was changed from {cap['default']:g} without a reason; run `pg cap --set {cap['value']:g} --reason ...`",
                    f"CAP {cap['value']:g}：hard_cap 从默认的 {cap['default']:g} 改过，但没写理由；用 `pg cap --set {cap['value']:g} --reason ...` 补上"))
    leaves = sorted(v for v in active if v in g.nodes and v != g.root and g.nodes[v]["status"] in OPEN_STATES)
    bare = [v for v in leaves if not g.nodes[v]["belief"].get("reason")]
    if bare:
        out.append((f"NO-REASON {id_list(bare)}: confidence stated without a reason; run `pg elicit <id> --reason ...`",
                    f"NO-REASON {id_list(bare)}：置信度没写理由；用 `pg elicit <id> --reason ...` 补上"))
    unjudged = [v for v in leaves if root_hard and v not in hard and not g.nodes[v].get("vs_root")]
    if unjudged:
        out.append((f"UNJUDGED {id_list(unjudged)}: the root is an open problem; say whether each is weaker than, equivalent to "
                    "or stronger than it (`pg set <id> --vs-root ...`)",
                    f"UNJUDGED {id_list(unjudged)}：根是公开难题；请判定每一条弱于、等价于还是强于根（`pg set <id> --vs-root ...`）"))
    if root_hard and p_root is not None and p_root > g.cfg["optimistic_P"]:
        out.append((f"OPTIMISTIC {g.root}: P(root) {p_root:.2f} for an open problem; some leaf must be rated too high, check their reasons",
                    f"OPTIMISTIC {g.root}：公开难题的 P(根) 却有 {p_root:.2f}；一定有叶子估得太高，逐条核对理由"))
    for v, n in g.nodes.items():
        if n["status"] == "library" and n.get("lib_problem"):
            out.append((f"LIBRARY {v}: not usable as a library theorem ({n['lib_problem']})",
                        f"LIBRARY {v}：不能当库定理用（{n['lib_problem']}）"))
    for i, it in [*g.nodes.items(), *g.edges.items()]:
        if it.get("status") in ("refuted", "archived"):
            continue
        if it.get("tainted"):
            out.append((f"TAINTED {i}: {it['tainted']}",) * 2)
        if it.get("drift"):
            out.append((f"DRIFT {i}: Lean statement changed since registration", f"DRIFT {i}：Lean 陈述在登记之后被改过"))
    for v, n in g.nodes.items():
        if n["status"] not in OPEN_STATES:
            continue
        b = n["belief"]
        ph = capped(g, v, p_horizon(b, g.cfg), hard)
        if imp.get(v, 0) >= g.cfg["bottleneck_I"] and ph < g.cfg["bottleneck_P"]:
            out.append((f"BOTTLENECK {v}: importance {imp[v]:.2f} but P(prove within H) {ph:.2f}; EXPAND around it",
                        f"BOTTLENECK {v}：重要度 {imp[v]:.2f}，但 P(视野内证出) 只有 {ph:.2f}；用 EXPAND 找绕开它的路线"))
        if n.get("fails_since_expand", 0) >= g.cfg["fail_limit"]:
            out.append((f"STALE {v}: {n['fails_since_expand']} failures since last new idea; do EXPAND or TEST, not another ATTEMPT",
                        f"STALE {v}：上次换思路后已失败 {n['fails_since_expand']} 次；先做 EXPAND 或 TEST，不要再 ATTEMPT"))
        t = tau_post(b, g.cfg)
        if t < 0.5 and b["k"] > 0:
            out.append((f"SUSPECT-FALSE {v}: P(true) fell to {t:.2f}; TEST / try disproof",
                        f"SUSPECT-FALSE {v}：P(为真) 降到 {t:.2f}；先 TEST 或尝试证否"))
    return out


def conditional_result(g: Graph, dc: dict, remaining: float | None) -> dict:
    """The root follows once the cited results are accepted: what is left is to formalize them."""
    need, stack, seen = [], [g.root], set()
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        if is_done(g.nodes[v]):
            continue
        if is_cited(g.nodes[v]):
            need.append(v)
        else:
            stack += g.edges[dc["via"][v]]["tails"]
    need.sort(key=lambda v: g.nodes[v].get("cost", 1.0))
    al = alerts(g, {})
    al.insert(0, (f"CONDITIONAL {id_list(need)}: the root follows from verified items plus these cited results; it is not proved "
                  "until they are formalized and audited",
                  f"CONDITIONAL {id_list(need)}：根可由已验证的部分加上这些引用结果推出；它们形式化并通过审计之前，不算证出"))
    return {"done": False, "conditional": need, "cited": need, "p_root_graph": 1.0, "p_root_with_expand": 1.0,
            "budget": budget_state(g, remaining), "horizons": None, "cheap": [],
            "picks": [{"action": "FORMALIZE", "target": v, "plan": [v], "note": "cited result: port or prove it in Lean"} for v in need],
            "routes": [], "key_nodes": [], "alerts": [en for en, _ in al], "alerts_zh": [cn for _, cn in al]}


def recommend(g: Graph, batch: int = 1, seed: int | None = None, policy: str = "mc",
              remaining: float | None = None) -> dict:
    dp = derived_proved(g)
    if dp["proved"][g.root]:
        fin = g.d.get("final") or {}
        if fin.get("ok") and all(dp["proved"].get(v) for v in fin.get("nodes", [])):
            return {"done": True, "final": True,
                    "message": f"PROVED: {fin['decl']} was assembled and passed the audit ({fin['at']}); nothing left to do for the root"}
        return {"done": True, "final": False,
                "message": "root is derivable from Lean-verified items; run `pg audit` to assemble Final.lean"}
    dc = derived_proved(g, cited=True)
    if dc["proved"][g.root]:
        return conditional_result(g, dc, remaining)
    rng = random.Random(seed)
    K = int(g.cfg["plans_k"])
    pv0, cv0 = item_probs(g, None)
    mean_plans = enumerate_plans(g, pv0, cv0, max(K, 20))
    active = set().union(*mean_plans) if mean_plans else set()
    bud = budget_state(g, remaining)
    H_of = budget_horizons(g, mean_plans, cv0, bud["remaining"]) if (bud["remaining"] is not None and mean_plans) else None
    mc = mc_analysis(g, with_expand=False, seed=1, H_of=H_of)
    mcx = mc_analysis(g, with_expand=True, seed=2, importance=False, H_of=H_of)
    imp = mc["importance"]
    imp_x = imp  # importance used for EXPAND items
    if H_of is not None and g.cfg.get("bh_expand_fixed", True) and any(i.startswith("X:") for i in active):
        imp_x = mc_analysis(g, with_expand=False, seed=1)["importance"]
    picks, seen = [], set()
    if policy == "mc":
        # default: maximise expected gain in P(root) per unit cost (best in simulation, see references/scoring.md §8)
        scores = {}
        for iid in active:
            if iid.startswith("X:"):
                v = iid[2:]
                scores[iid] = pv0[iid] * imp_x.get(v, 0) / item_cost(g, iid)
            else:
                scores[iid] = pv0[iid] * imp.get(iid, 0) / cv0[iid]
        ranked = [i for i in sorted(scores, key=lambda i: -scores[i]) if scores[i] > 0]
        if not ranked and mean_plans:  # P(root)=0 in every world: fall back to the best plan's fail-first item
            ranked = plan_index(mean_plans[0], pv0, cv0)[3]
        for iid in ranked[:batch]:
            plan = next((plan_index(pl, pv0, cv0)[3] for pl in mean_plans if iid in pl), [iid])
            picks.append({"action": action_for(g, iid), "target": iid[2:] if iid.startswith("X:") else iid,
                          "plan": plan, "score": round(scores.get(iid, 0), 4),
                          "p_attempt": round(pv0[iid], 3),
                          "importance": round(imp_x.get(iid[2:], 0) if iid.startswith("X:") else imp.get(iid, 0), 3)})
        if not mean_plans:
            picks.append({"action": "EXPAND", "target": g.root, "plan": [], "score": 0,
                          "note": "no route left: propose new decompositions of the root"})
    if policy == "plan" and mean_plans:
        for iid in plan_index(mean_plans[0], pv0, cv0)[3][:batch]:
            picks.append({"action": action_for(g, iid), "target": iid[2:] if iid.startswith("X:") else iid,
                          "plan": plan_index(mean_plans[0], pv0, cv0)[3]})
    for _ in range(max(batch * 6, 6) if policy == "ts" else 0):
        pv, cv = item_probs(g, rng)
        plans = enumerate_plans(g, pv, cv, K)
        if not plans:
            continue
        best = plans[0]
        rho, P, EC, order = plan_index(best, pv, cv)
        first = order[0]
        if first in seen:
            continue
        seen.add(first)
        picks.append({"action": action_for(g, first), "target": first[2:] if first.startswith("X:") else first,
                      "plan": order, "plan_P_sampled": round(P, 4), "plan_EC_sampled": round(EC, 3)})
        if len(picks) >= batch:
            break
    routes = []
    for pl in mean_plans[:5]:
        rho, P, EC, order = plan_index(pl, pv0, cv0)
        routes.append({"plan": order, "P": round(P, 4), "EC": round(EC, 3), "rho": round(rho, 4)})
    al = alerts(g, imp, active, mc["p_root"])
    if bud["remaining"] is not None and bud["remaining"] <= 0:
        al.insert(0, (f"BUDGET {bud['spent']} of {bud['budget']} standard attempts spent; report to the user and ask "
                      "whether to extend (`pg budget --set N`) before continuing",
                      f"BUDGET 预算 {bud['budget']} 次标准尝试已用 {bud['spent']}；先向用户汇报，问是否追加（`pg budget --set N`）"))
    return {"done": False, "p_root_graph": mc["p_root"], "p_root_with_expand": mcx["p_root"],
            "budget": bud, "horizons": H_of, "cited": cited_support(g),
            "cheap": cheap_actions(g, active, imp), "picks": picks, "routes": routes,
            "key_nodes": sorted(imp.items(), key=lambda kv: -kv[1])[:8],
            "alerts": [en for en, _ in al], "alerts_zh": [cn for _, cn in al]}


# ---------------------------------------------------------------- Lean interaction

AUDIT_PRELUDE = r'''
open Lean Elab Command Meta

elab "#pg_audit " ids:ident* : command => do
  for id in ids do
    let n := id.getId
    let env ← getEnv
    match env.find? n with
    | none => IO.println s!"PGAUDIT {(Json.mkObj [("decl", toJson n.toString), ("found", toJson false)]).compress}"
    | some ci =>
      let axs ← collectAxioms n
      let ty ← liftTermElabM do
        let f ← ppExpr ci.type
        pure (toString f)
      let obj := Json.mkObj [("decl", toJson n.toString), ("found", toJson true),
        ("type", toJson ty), ("hash", toJson (toString ci.type.hash)),
        ("axioms", toJson (axs.map (·.toString))), ("unsafe", toJson ci.isUnsafe)]
      IO.println s!"PGAUDIT {obj.compress}"

elab "#pg_glue " g:ident " from " ts:ident* " into " h:ident : command => do
  let env ← getEnv
  let report (ok : Bool) (msg : String) : CommandElabM Unit :=
    IO.println s!"PGGLUE {(Json.mkObj [("glue", toJson g.getId.toString), ("ok", toJson ok), ("msg", toJson msg)]).compress}"
  let some gci := env.find? g.getId | report false "glue not found"
  let some hci := env.find? h.getId | report false "head not found"
  let mut tys : Array Expr := #[]
  for t in ts do
    match env.find? t.getId with
    | some c => tys := tys.push c.type
    | none => report false s!"tail {t.getId} not found"; return
  let expected := tys.foldr (fun ty acc => Expr.forallE `h ty acc .default) hci.type
  let ok ← liftTermElabM do Meta.isDefEq gci.type expected
  report ok (if ok then "type matches tails → head" else "glue type does not match tails → head")

elab "#pg_scan " mods:ident* : command => do
  let env ← getEnv
  let wanted := mods.map (·.getId)
  for (n, idx) in env.const2ModIdx.toList do
    let m := env.header.moduleNames[idx.toNat]!
    if wanted.contains m && !n.isInternal then
      match env.find? n with
      | some (.thmInfo ti) =>
        let axs ← collectAxioms n
        let ty ← liftTermElabM do
          let f ← ppExpr ti.type
          pure (toString f)
        IO.println s!"PGSCAN {(Json.mkObj [("decl", toJson n.toString), ("module", toJson m.toString), ("type", toJson ty), ("hash", toJson (toString ti.type.hash)), ("axioms", toJson (axs.map (·.toString)))]).compress}"
      | _ => pure ()
'''


def run(cmd, cwd: Path, timeout: int) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, timeout=timeout)


def lake_build(g: Graph, modules: list) -> dict:
    """Build modules; return {module: (ok, log)}. Falls back to one-by-one on failure."""
    res = {}
    if not modules:
        return res
    t = int(g.cfg["build_timeout"])
    p = run(["lake", "build", *modules], g.lean_root, t)
    if p.returncode == 0:
        return {m: (True, "") for m in modules}
    for m in modules:
        q = run(["lake", "build", m], g.lean_root, t)
        res[m] = (q.returncode == 0, (q.stdout + q.stderr)[-4000:])
    return res


def lean_eval(g: Graph, imports: list, body: str) -> str:
    adir = g.pgdir / ".audit"
    adir.mkdir(exist_ok=True)
    f = adir / "PGAudit.lean"
    src = "import Lean\n" + "".join(f"import {m}\n" for m in imports) + AUDIT_PRELUDE + "\n" + body + "\n"
    f.write_text(src, encoding="utf-8")
    p = run(["lake", "env", "lean", str(f)], g.lean_root, int(g.cfg["build_timeout"]))
    out = p.stdout + p.stderr
    if p.returncode != 0 and "PGAUDIT" not in out and "PGSCAN" not in out:
        die("audit file failed to elaborate:\n" + out[-3000:])
    return out


def denylist_hits(path: Path) -> list:
    if not path.exists():
        return []
    txt = path.read_text(encoding="utf-8", errors="replace")
    return [w for w in DENYLIST if w in txt]


def lean_header(g: Graph, extra_imports=()) -> str:
    imps = list(g.cfg["default_imports"]) + [m for m in extra_imports if m]
    seen, lines = set(), []
    for m in imps:
        if m not in seen:
            seen.add(m)
            lines.append(f"import {m}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- commands

def cmd_init(a):
    pgdir = Path.cwd() / "proofgraph"
    if (pgdir / "graph.json").exists() and not a.force:
        die("proofgraph/graph.json already exists (use --force to overwrite)")
    lean_root = Path(a.lean_root).resolve()
    if not (lean_root / "lakefile.toml").exists() and not (lean_root / "lakefile.lean").exists():
        die(f"{lean_root} is not a Lake project (no lakefile)")
    pgdir.mkdir(exist_ok=True)
    (pgdir / "attempts").mkdir(exist_ok=True)
    cfg = {}
    if a.imports is not None:
        cfg["default_imports"] = [m for m in a.imports.split(",") if m]
    if a.budget is not None:
        cfg["budget"] = float(a.budget)
    if a.lang:
        cfg["lang"] = a.lang
    data = {
        "version": 1, "pg_version": VERSION, "created": now(),
        "project": {"lean_root": os.path.relpath(lean_root, pgdir), "module_prefix": a.module_prefix},
        "config": cfg, "root": "N0", "nodes": {}, "edges": {}, "attempts": [],
    }
    g = Graph(pgdir / "graph.json", data)
    g.d["config"] = {**DEFAULT_CONFIG, **cfg}
    node = make_node(g, "N0", "target", a.root_decl, a.root_module, a.informal, a.s_true, a.s_prove, a.cost, a.tags, "root")
    node["frozen"] = True
    if a.open_problem:
        node["open_problem"] = a.open_problem == "yes"
    g.nodes["N0"] = node
    g.d["config"] = cfg  # persist only overrides
    g.save()
    print(f"initialized {pgdir}/graph.json with root N0 = {a.root_decl}")
    print("next: `pg audit` to register the root statement fingerprint")


def make_node(g, nid, kind, decl, module, informal, s_true, s_prove, cost, tags, prov, status=None):
    cfg = {**DEFAULT_CONFIG, **g.d.get("config", {})}
    return {
        "id": nid, "kind": kind, "lean_decl": decl, "lean_module": module,
        "informal": informal or "", "status": status or ("open" if decl else "informal"),
        "belief": new_belief(s_true, s_prove, cfg), "cost": float(cost),
        "tags": [t for t in (tags or "").split(",") if t], "provenance": prov or "",
        "attempts": [], "created": now(), "searched": False, "testable": False,
        "n_expand": 0, "fails_since_expand": 0,
    }


def cmd_add_node(a):
    g = Graph.find()
    nid = a.id or g.next_id("N")
    if nid in g.nodes:
        die(f"{nid} exists")
    prefix = g.d["project"]["module_prefix"]
    decl, module = a.decl, a.module
    status = None
    if a.stmt:
        decl = decl or f"{prefix}.{nid}"
        module = module or f"{prefix}.{nid}"
        path = g.module_path(module)
        if path.exists() and not a.force:
            die(f"{path} exists")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(lean_header(g, (a.imports or "").split(",")) +
                        f"\n/-- {a.informal or ''} -/\ntheorem {decl} :\n    {a.stmt} := by\n  sorry\n", encoding="utf-8")
    kind = a.kind
    if kind == "library" and not decl:
        if not a.provenance:
            die("a library node needs --decl <Lean name>; for a published result without one use --kind cited --source \"<reference>\"")
        print("note: no Lean declaration given, so this is stored as a cited result (--kind cited)")
        kind = "cited"
    if kind == "cited" and not a.provenance.strip():
        die("a cited result needs --source: where it is proved (paper, theorem number, link, or the Lean project)")
    if kind in ("external", "library", "cited"):
        status = kind
    elif a.s_true is None or a.s_prove is None:
        die("--s-true and --s-prove are required for a statement that still has to be proved")
    node = make_node(g, nid, kind, decl, module, a.informal, 0.95 if a.s_true is None else a.s_true,
                     0.3 if a.s_prove is None else a.s_prove, a.cost, a.tags, a.provenance, status)
    node["testable"] = bool(a.testable)
    if a.origin:
        node["origin"] = a.origin
    if a.vs_root:
        node["vs_root"] = a.vs_root
    if a.open_problem:
        node["open_problem"] = a.open_problem == "yes"
    if a.reason.strip():
        node["belief"]["reason"] = a.reason.strip()
    g.nodes[nid] = node
    g.save()
    msg = f"added {nid} ({node['status']})"
    if a.stmt:
        msg += f"; stub written to {g.module_path(module)}"
        if not a.no_check:
            r = lake_build(g, [module])[module]
            if not r[0]:
                msg += "\nWARNING: stub does not type-check yet:\n" + r[1][-1500:]
            else:
                msg += "; type-checks"
    if status is None and not a.reason.strip():
        msg += "\nno --reason given: state why with `pg elicit " + nid + " --reason ...` before relying on the score"
    msg += cap_note(g, nid)
    print(msg)


def cap_note(g: Graph, iid: str) -> str:
    """Tell the user when a probability was capped, and how to undo a wrong classification."""
    why = hard_items(g).get(iid)
    if not why:
        return ""
    msg = f"\ncapped at {g.cfg['hard_cap']} within the horizon: {HARD_WHY[why][0]}"
    if why != "open" and g.nodes[g.root].get("open_problem") is None:
        msg += (f"\n{g.root} is taken to be an open problem. If it is a known theorem, where an equivalent form can be much easier, "
                f"run `pg set {g.root} --open-problem no`")
    return msg


def cmd_add_edge(a):
    g = Graph.find()
    eid = a.id or g.next_id("E")
    if eid in g.edges:
        die(f"{eid} exists")
    tails = [t for t in a.tails.split(",") if t] if a.tails else []
    for v in [a.head, *tails]:
        if v not in g.nodes:
            die(f"unknown node {v}")
    prefix = g.d["project"]["module_prefix"]
    decl = a.decl or f"{prefix}.{eid}"
    module = a.module or f"{prefix}.{eid}"
    path = g.module_path(module)
    if not a.decl:
        nodes = [g.nodes[v] for v in [*tails, a.head]]
        if any(not n.get("lean_decl") for n in nodes):
            die("all tails and the head need a Lean declaration before a glue stub can be generated")
        imps = sorted({n["lean_module"] for n in nodes if n.get("lean_module")})
        binders = " ".join(f"(h{i} : type_of% @{g.nodes[t]['lean_decl']})" for i, t in enumerate(tails))
        if path.exists() and not a.force:
            die(f"{path} exists")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(lean_header(g, imps) +
                        f"\n/-- {a.strategy}: {a.informal or ''} -/\ntheorem {decl} {binders} :\n"
                        f"    type_of% @{g.nodes[a.head]['lean_decl']} := by\n  sorry\n", encoding="utf-8")
    cfg = g.cfg
    e = {"id": eid, "head": a.head, "tails": tails, "strategy": a.strategy, "informal": a.informal or "",
         "lean_decl": decl, "lean_module": module, "glue_status": "sketch",
         "belief": new_belief(0.95, a.s_glue if a.s_glue is not None else cfg["glue_default"], cfg),
         "cost": float(a.cost), "provenance": a.provenance or "", "attempts": [], "created": now()}
    g.edges[eid] = e
    g.save()
    print(f"added {eid}: {' ∧ '.join(tails) or '⊤'} ⟹ {a.head}; glue stub {path}")


def cmd_set(a):
    g = Graph.find()
    it = g.item(a.id)
    if a.status:
        if a.status in ("proved",) and a.id in g.nodes:
            die("status 'proved' is only set by `pg audit`")
        if a.status == "cited" and not (a.source or it.get("provenance", "")).strip():
            die("a cited result needs --source: where it is proved (paper, theorem number, link, or the Lean project)")
        if a.status == "library" and not (a.decl or it.get("lean_decl")):
            die("status 'library' needs --decl <Lean name>; for a published result without one use --status cited --source ...")
        if a.status == "refuted" and it.get("status") != "refuted" and "belief" in it:
            write_truth_event(g, a.id, "refuted")
        it["status"] = a.status
    if a.searched:
        it["searched"] = True
    if a.testable is not None:
        it["testable"] = a.testable == "yes"
    if a.cost is not None:
        it["cost"] = a.cost
    if a.informal:
        it["informal"] = a.informal
    if a.tags:
        it["tags"] = [t for t in a.tags.split(",") if t]
    if a.source:
        it["provenance"] = a.source
    if a.origin and a.id in g.nodes:
        it["origin"] = a.origin
    if a.vs_root and a.id in g.nodes:
        it["vs_root"] = a.vs_root
    if a.open_problem and a.id in g.nodes:
        it["open_problem"] = a.open_problem == "yes"
    if a.decl:
        it["lean_decl"] = a.decl
        it.pop("lib_problem", None)
    if a.module:
        it["lean_module"] = a.module
    if a.glue_status and a.id in g.edges:
        if a.glue_status == "verified":
            die("glue 'verified' is only set by `pg audit`")
        it["glue_status"] = a.glue_status
    g.save()
    print(f"updated {a.id}" + (cap_note(g, a.id) if a.vs_root or a.open_problem else ""))


def cmd_elicit(a):
    g = Graph.find()
    it = g.item(a.id)
    b = it["belief"]
    if not a.reason.strip():
        die("--reason must say why: what makes the statement plausible, and what makes it provable in one attempt")
    if a.critic:
        b.setdefault("critic", []).append({"s_true": snap_bin(a.s_true), "s_prove": snap_bin(a.s_prove), "at": now(),
                                           "reason": a.reason.strip()})
        st = sigmoid((logit(b["s_true"]) + logit(snap_bin(a.s_true))) / 2)
        sp = sigmoid((logit(b["s_prove"]) + logit(snap_bin(a.s_prove))) / 2)
    else:
        st, sp = a.s_true, a.s_prove
    nb = new_belief(st, sp, g.cfg)
    nb.update({"k": b["k"], "tests": b.get("tests", 0), "critic": b.get("critic", [])})
    if a.critic:
        nb["s_true"], nb["s_prove"] = b["s_true"], b["s_prove"]
        if b.get("reason"):
            nb["reason"] = b["reason"]
    else:
        nb["reason"] = a.reason.strip()
    it["belief"] = nb
    if a.vs_root and a.id in g.nodes:
        it["vs_root"] = a.vs_root
    if a.cost is not None:
        it["cost"] = a.cost
    g.save()
    print(f"{a.id}: P(true)={tau_post(nb, g.cfg):.2f}  P(one attempt)={p_try(g, a.id):.3g}" + cap_note(g, a.id))


def p_try(g: Graph, iid: str, hard: dict | None = None) -> float:
    """P(one attempt proves the item), after the cap for items as hard as an open root."""
    return capped(g, iid, p_attempt(g.item(iid)["belief"], g.cfg), hard_items(g) if hard is None else hard, True)


def p_within(g: Graph, iid: str, hard: dict | None = None) -> float:
    return capped(g, iid, p_horizon(g.item(iid)["belief"], g.cfg), hard_items(g) if hard is None else hard)


OUTCOMES = ["proved", "partial", "stuck", "lean_error", "refuted", "suspect_false", "budget_out",
            "found", "not_found", "test_pass", "test_fail", "expanded", "formalized", "glue_failed"]


def cmd_log(a):
    g = Graph.find()
    it = g.item(a.target)
    b = it["belief"]
    aid = f"A{len(g.d['attempts']):04d}"
    rec = {"id": aid, "date": now(), "target": a.target, "action": a.action, "outcome": a.outcome,
           "approach": a.approach or "", "differs_from": a.differs_from or "", "cost": a.cost,
           "elicited": {"s_true": b["s_true"], "s_prove": b["s_prove"]},
           "p_attempt_before": round(p_try(g, a.target), 4), "k_before": round(b["k"], 3),
           "tests_before": b.get("tests", 0), "lesson": a.lesson or "",
           "stuck_goal": a.stuck_goal or ""}
    weight = min(1.0, max(0.0, a.cost / max(1e-6, it.get("cost", 1.0))))
    act, out = a.action, a.outcome
    if act in ("ATTEMPT", "GLUE"):
        if out in ("stuck", "budget_out", "glue_failed"):
            b["k"] += weight
            it["fails_since_expand"] = it.get("fails_since_expand", 0) + 1
        elif out == "lean_error":
            b["k"] += 0.25 * weight  # mostly a formalization obstacle, weak evidence
            it["fails_since_expand"] = it.get("fails_since_expand", 0) + 1
        elif out == "partial":
            it["fails_since_expand"] = 0
        elif out == "proved":
            rec["note"] = "candidate proof; status changes only after `pg audit`"
        if out in ("stuck", "budget_out", "proved") and act == "ATTEMPT" and not b.get("unstated"):
            write_calibration(g, rec, success=(out == "proved"))
    if act == "SEARCH":
        it["searched"] = True
    if act == "TEST":
        if out == "test_pass":
            b["tests"] = b.get("tests", 0) + 1
        elif out in ("test_fail", "suspect_false"):
            b["tau0"] = min(b["tau0"], 0.05)
            if out == "test_fail":
                write_truth_event(g, a.target, "test_fail")
    if out == "refuted":
        rec["note"] = "refutation must be Lean-checked; record its declaration with `pg set --status refuted` after audit"
    if act == "EXPAND":
        it["n_expand"] = it.get("n_expand", 0) + 1
        it["fails_since_expand"] = 0
    if act == "FORMALIZE" and out == "formalized" and it.get("status") == "informal":
        it["status"] = "open"
    if act == "GLUE":
        it["glue_tried"] = True
    it.setdefault("attempts", []).append(aid)
    g.d["attempts"].append(rec)
    note = g.pgdir / "attempts" / f"{aid}_{a.target}.md"
    note.write_text(
        f"# {aid} {act} {a.target} → {out}\n\n- date: {rec['date']}\n- cost: {a.cost}\n"
        f"- P(one attempt) before: {rec['p_attempt_before']}\n\n## Approach\n\n{rec['approach']}\n\n"
        f"## Differs from earlier attempts\n\n{rec['differs_from']}\n\n## Stuck goal / diagnostics\n\n"
        f"```\n{rec['stuck_goal']}\n```\n\n## Lesson\n\n{rec['lesson']}\n", encoding="utf-8")
    g.save()
    print(f"logged {aid}; {a.target}: P(true)={tau_post(b, g.cfg):.2f} P(one attempt)={p_try(g, a.target):.3g}")


def write_calibration(g: Graph, rec: dict, success: bool):
    """One row per ATTEMPT outcome.  k_before (failures so far) lets a later fit separate 'false' from 'hard'."""
    it = g.item(rec["target"])
    row = {"type": "attempt", "date": rec["date"], "project": str(g.pgdir.parent), "target": rec["target"],
           "decl": it.get("lean_decl"), "s_true": rec["elicited"]["s_true"], "s_prove": rec["elicited"]["s_prove"],
           "k_before": rec["k_before"], "tests_before": rec["tests_before"],
           "success": int(success), "pg_version": VERSION}
    _append_calibration(g, row)


def write_truth_event(g: Graph, target: str, event: str):
    """Direct evidence on truth: 'proved' (Lean-audited), 'refuted', 'test_fail'.

    Joined with attempt rows by (project, target), these are what a calibration fit needs to tell a false
    lemma from a hard one; attempt outcomes alone cannot (references/algorithm_exploration.md)."""
    it = g.item(target)
    b = it.get("belief") or {}
    row = {"type": "truth", "date": now(), "project": str(g.pgdir.parent), "target": target,
           "decl": it.get("lean_decl"), "event": event, "s_true": None if b.get("unstated") else b.get("s_true"),
           "s_prove": None if b.get("unstated") else b.get("s_prove"),
           "k": round(b.get("k", 0.0), 3), "pg_version": VERSION}
    _append_calibration(g, row)


def _append_calibration(g: Graph, row: dict):
    for f in (g.pgdir / "calibration.jsonl", GLOBAL_HOME / "calibration.jsonl"):
        try:
            f.parent.mkdir(parents=True, exist_ok=True)
            with f.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(row) + "\n")
        except OSError:
            pass


def unprove(it: dict, why: str):
    """The audit no longer backs this node: a proved one falls back to what it was, a library one is marked unusable."""
    if it["status"] == "proved":
        it["status"] = "cited" if it.get("was_cited") else "open"
    elif it["status"] == "library":
        it["lib_problem"] = why


def cmd_audit(a):
    g = Graph.find()
    allowed = set(g.cfg["allowed_axioms"])
    items = [(iid, it) for iid, it in [*g.nodes.items(), *g.edges.items()]
             if it.get("lean_decl") and it.get("status") not in ("external",)]
    mods = sorted({it["lean_module"] for _, it in items if it.get("lean_module")})
    builds = lake_build(g, mods)
    good_mods = [m for m in mods if builds.get(m, (True, ""))[0]]
    lib_imports = [m for m in g.cfg.get("library_imports", [])]
    decls = [it["lean_decl"] for _, it in items if not it.get("lean_module") or it["lean_module"] in good_mods]
    body = ""
    if decls:
        body += "#pg_audit " + " ".join(decls) + "\n"
    for eid, e in g.edges.items():
        if e.get("lean_module") in good_mods and all(g.nodes[v].get("lean_decl") for v in [*e["tails"], e["head"]]):
            body += (f"#pg_glue {e['lean_decl']} from " + " ".join(g.nodes[t]["lean_decl"] for t in e["tails"]) +
                     f" into {g.nodes[e['head']]['lean_decl']}\n")
    imports = sorted(set(good_mods) | set(lib_imports) | set(g.cfg["default_imports"]))
    out = lean_eval(g, imports, body) if body else ""
    info = {}
    glue_ok = {}
    for line in out.splitlines():
        if line.startswith("PGAUDIT "):
            j = json.loads(line[8:])
            info[j["decl"]] = j
        elif line.startswith("PGGLUE "):
            j = json.loads(line[7:])
            glue_ok[j["glue"]] = j
    report = []
    for iid, it in items:
        decl, mod = it["lean_decl"], it.get("lean_module")
        is_edge = iid in g.edges
        if mod and mod not in good_mods:
            it["lean_error"] = builds[mod][1][-1500:]
            report.append(f"{iid}: BUILD FAILED ({mod})")
            if is_edge:
                it["glue_status"] = "sketch" if it["glue_status"] == "verified" else it["glue_status"]
            else:
                unprove(it, "its module does not build")
            continue
        it.pop("lean_error", None)
        j = info.get(decl)
        if not j or not j.get("found"):
            report.append(f"{iid}: declaration {decl} NOT FOUND")
            if not is_edge:
                unprove(it, f"{decl} not found")
            continue
        axs = set(j["axioms"])
        bad = sorted(axs - allowed - {"sorryAx"})
        deny = denylist_hits(g.module_path(mod)) if mod else []
        if it.get("hash") is None:
            it["hash"] = j["hash"]
            it["lean_type"] = j["type"]
        drift = it["hash"] != j["hash"]
        it["drift"] = drift
        taint = []
        if bad:
            taint.append("non-standard axioms: " + ", ".join(bad))
        if deny:
            taint.append("denylisted constructs in file: " + ", ".join(deny))
        if j.get("unsafe"):
            taint.append("unsafe declaration")
        it["tainted"] = "; ".join(taint) if taint else ""
        clean = "sorryAx" not in axs and not taint and not drift
        if is_edge:
            gj = glue_ok.get(decl, {"ok": False, "msg": "glue check missing"})
            if clean and gj["ok"]:
                it["glue_status"] = "verified"
            elif it["glue_status"] == "verified":
                it["glue_status"] = "sketch"
            if not gj["ok"]:
                taint.append(gj["msg"])
                it["tainted"] = "; ".join(taint)
            report.append(f"{iid}: glue {it['glue_status']}" + (f"  [{it['tainted']}]" if it["tainted"] else "") +
                          ("  DRIFT" if drift else ""))
        else:
            if it["status"] == "library":
                it.pop("lib_problem", None)
                if not clean:
                    unprove(it, "uses sorry" if "sorryAx" in axs else it["tainted"] or "its statement changed")
                    report.append(f"{iid}: library item rejected ({it['lib_problem']})")
                continue
            if clean:
                if it["status"] != "proved" and "belief" in it:
                    write_truth_event(g, iid, "proved")
                if it["status"] == "cited":
                    it["was_cited"] = True
                it["status"] = "proved"
            else:
                unprove(it, "")
            if drift and it.get("frozen"):
                report.append(f"{iid}: ROOT STATEMENT CHANGED — fingerprint mismatch; restore it or ask the user")
            report.append(f"{iid}: {it['status']}" + ("  sorryAx" if "sorryAx" in axs else "") +
                          (f"  [{it['tainted']}]" if it["tainted"] else "") + ("  DRIFT" if drift else ""))
    dp = derived_proved(g)
    root_ok = dp["proved"][g.root] and not g.nodes[g.root].get("drift")
    g.d["last_audit"] = {"at": now(), "root_derivable": root_ok}
    if g.d.get("final", {}).get("ok"):
        g.d["final"] = {**g.d["final"], "ok": False, "stale": "re-audit pending"}
    g.save()
    print("\n".join(report) if report else "nothing to audit")
    if root_ok:
        print("\nroot is derivable from verified items → assembling Final.lean")
        final_assemble(g, dp)


def proof_term(g: Graph, v: str, via: dict) -> str:
    n = g.nodes[v]
    if is_done(n):
        return f"@{n['lean_decl']}"
    e = g.edges[via[v]]
    return "(" + " ".join([f"@{e['lean_decl']}"] + [proof_term(g, t, via) for t in e["tails"]]) + ")"


def final_assemble(g: Graph, dp: dict):
    prefix = g.d["project"]["module_prefix"]
    root = g.nodes[g.root]
    used_nodes, used_edges = set(), set()

    def walk(v):
        used_nodes.add(v)
        if not is_done(g.nodes[v]):
            used_edges.add(dp["via"][v])
            for t in g.edges[dp["via"][v]]["tails"]:
                walk(t)
    walk(g.root)
    mods = sorted({g.nodes[v]["lean_module"] for v in used_nodes if g.nodes[v].get("lean_module")} |
                  {g.edges[e]["lean_module"] for e in used_edges})
    module = f"{prefix}.Final"
    decl = f"{prefix}.Final.root"
    term = proof_term(g, g.root, dp["via"])
    path = g.module_path(module)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(lean_header(g, mods) + f"\n/-- Assembled by pg from Lean-verified nodes and glue. -/\n"
                    f"theorem {decl} : type_of% @{root['lean_decl']} :=\n  {term}\n", encoding="utf-8")
    b = lake_build(g, [module])[module]
    if not b[0]:
        print("Final.lean FAILED to build:\n" + b[1][-2000:])
        g.d["final"] = {"ok": False, "at": now()}
        g.save()
        return
    out = lean_eval(g, [module], f"#pg_audit {decl} {root['lean_decl']}")
    j = next((json.loads(l[8:]) for l in out.splitlines() if l.startswith("PGAUDIT ") and f'"{decl}"' in l), None)
    axs = set(j["axioms"]) if j else {"?"}
    bad = sorted(axs - set(g.cfg["allowed_axioms"]))
    root_hash_ok = j is not None and j["hash"] == root.get("hash")
    ok = j is not None and not bad and root_hash_ok
    g.d["final"] = {"ok": ok, "at": now(), "decl": decl, "module": module, "axioms": sorted(axs),
                    "nodes": sorted(used_nodes), "edges": sorted(used_edges),
                    "external_assumptions": sorted(v for v in used_nodes if g.nodes[v]["kind"] == "external")}
    g.save()
    if ok:
        print(f"FINAL OK: {decl} : <root statement>, axioms {sorted(axs)}, nodes {len(used_nodes)}, glue {len(used_edges)}")
    else:
        print(f"FINAL REJECTED: axioms {sorted(axs)}; root fingerprint ok: {root_hash_ok}")


def cmd_import(a):
    g = Graph.find()
    if bool(a.modules) == bool(a.list):
        die("give either --modules (Lean modules of this project) or --list (a Markdown or JSON list of results)")
    if a.list:
        return import_list(g, a)
    import_modules(g, [m for m in a.modules.split(",") if m])


def import_modules(g: Graph, mods: list):
    out = lean_eval(g, mods, "#pg_scan " + " ".join(mods))
    existing = {n.get("lean_decl") for n in g.nodes.values()}
    allowed = set(g.cfg["allowed_axioms"])
    k = 0
    for line in out.splitlines():
        if not line.startswith("PGSCAN "):
            continue
        j = json.loads(line[7:])
        if j["decl"] in existing:
            continue
        nid = g.next_id("N")
        axs = set(j["axioms"])
        clean = not (axs - allowed)
        node = make_node(g, nid, "lemma", j["decl"], j["module"], "", 0.95 if clean else 0.7, 0.3, 1.0,
                         "imported", f"imported from {j['module']}")
        node["status"] = "proved" if clean else "open"
        node["hash"], node["lean_type"] = j["hash"], j["type"]
        node["searched"] = True
        node["belief"]["unstated"] = True
        if axs - allowed - {"sorryAx"}:
            node["tainted"] = "non-standard axioms: " + ", ".join(sorted(axs - allowed - {"sorryAx"}))
        g.nodes[nid] = node
        k += 1
    for m in mods:
        g.d.setdefault("module_imports", {})[m] = file_digest(g.module_path(m))
    g.save()
    print(f"imported {k} theorems from {', '.join(mods)} (proved ones are usable facts; open ones are candidate nodes)")


# ---------------------------------------------------------------- lists of results (theorem libraries)

LIST_STATUS = ("cited", "external", "informal", "open", "library", "refuted", "archived")
FIELD_ALIASES = {
    "statement": ("statement", "description", "陈述", "命题", "说明"),
    "source": ("source", "citation", "reference", "来源", "引用", "出处"),
    "status": ("status", "状态"), "level": ("level", "grade", "等级", "库等级"), "origin": ("origin", "来源类别"),
    "decl": ("lean", "decl", "lean name", "lean 全名"), "module": ("module", "模块"), "tags": ("tags", "标签")}
ALIAS = {w: k for k, ws in FIELD_ALIASES.items() for w in ws}
ID_PATTERN = r"[A-Za-z]\w*(?:-\w+)*-\d+\w*"
MD_FIELD = re.compile(r"^-\s+(?:\*\*)?([^：:*`\n]{1,30}?)(?:\*\*)?\s*[：:]\s*(?:\*\*)?\s*(.*)$")


def file_digest(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()[:16] if p.is_file() else ""


def plain(t: str) -> str:
    return re.sub(r"\*\*|~~", "", t).strip()


def md_entries(text: str, idre: re.Pattern) -> list:
    """Entries of a Markdown list of results.

    A heading `### <ID> title` followed by `- field: value` bullets, or a table row whose first cell is an ID.
    Lines under a bullet belong to it; bullets before any heading, and headings without an ID, are ignored."""
    out, cur, header = [], None, None
    lines = text.splitlines()
    fence = False
    for i, line in enumerate(lines):
        if line.lstrip().startswith("```"):
            fence = not fence
        if not fence and re.match(r"^#{1,6}\s", line):
            header, cur = None, None
            m = re.match(rf"^#+\s+(?:~~|\*\*)?({idre.pattern})(?![\w-])[\s:：.*]*(.*)$", line)
            if m:
                cur = {"id": m.group(1), "title": plain(m.group(2)), "fields": []}
                out.append(cur)
            continue
        if not fence and line.startswith("|"):
            cells = [plain(c.replace("\\|", "|")) for c in re.split(r"(?<!\\)\|", line.strip().strip("|"))]
            if i + 1 < len(lines) and re.match(r"^\|\s*:?-{3,}", lines[i + 1]):
                header = cells
            elif header and idre.fullmatch(cells[0]):
                fs = [[h, c] for h, c in zip(header[1:], cells[1:]) if c]
                out.append({"id": cells[0], "title": "", "fields": fs, "row": True})
            continue
        header = None
        if cur is None:
            continue
        m = None if fence else MD_FIELD.match(line)
        if m:
            cur["fields"].append([plain(m.group(1)), plain(m.group(2))])
        elif line.strip() and cur["fields"]:
            cur["fields"][-1][1] = (cur["fields"][-1][1] + "\n" + plain(line.strip())).strip()
        elif line.strip():
            cur["fields"].append(["statement", plain(line.strip())])
    return out


def level_status(level: str, levels: dict) -> str:
    """The status of the longest mapped prefix of a level such as 'K' or 'strong (read in full)'."""
    hit = max((k for k in levels if level.startswith(k)), key=len, default=None)
    return levels[hit] if hit is not None else ""


def read_list(g: Graph, spec: dict):
    """Parse a registered list. Returns ({id: entry}, [warnings])."""
    root = (g.pgdir / spec["path"]).resolve()
    files = [root] if root.is_file() else sorted(p for p in root.glob("*") if p.suffix.lower() in (".md", ".json")) if root.is_dir() else []
    if not files:
        return None, [f"{spec['path']} not found"]
    idre = re.compile(spec.get("id_pattern") or ID_PATTERN)
    only = re.compile(spec["only"]) if spec.get("only") else None
    raw, warn = {}, []
    for f in files:
        text = f.read_text(encoding="utf-8", errors="replace")
        if f.suffix.lower() == ".json":
            try:
                data = json.loads(text)
            except json.JSONDecodeError as ex:
                warn.append(f"{f.name}: not valid JSON ({ex})")
                continue
            data = data if isinstance(data, list) else data.get("entries", [])
            raws = []
            for d in data:
                if not isinstance(d, dict) or not d.get("id"):
                    warn.append(f"{f.name}: an entry without an id was skipped")
                    continue
                raws.append({"id": str(d["id"]), "title": str(d.get("title") or d.get("label") or ""),
                             "fields": [[k, ", ".join(map(str, v)) if isinstance(v, list) else str(v)] for k, v in d.items()
                                        if k not in ("id", "title", "label") and v not in (None, "", [])]})
        else:
            raws = md_entries(text, idre)
        for r in raws:
            if only and not only.search(r["id"]):
                continue
            if re.search(r"[\s,]", r["id"]):
                warn.append(f"{f.name}: id {r['id']!r} contains a space or comma and was skipped")
                continue
            if r["id"] in raw and not raw[r["id"]][0].get("row"):
                if not r.get("row"):  # a table that sums up entries given in full elsewhere is normal
                    warn.append(f"{r['id']} appears twice; the first one is used")
                continue
            if r["id"] not in raw or not r.get("row"):
                raw[r["id"]] = (r, f.name)
    entries = {i: normalize_entry(r, spec, fn, warn) for i, (r, fn) in raw.items()}
    return entries, warn


def normalize_entry(r: dict, spec: dict, fname: str, warn: list) -> dict:
    got, extra = {}, []
    for k, v in r["fields"]:
        key = ALIAS.get(k.lower())
        if key and key not in got:
            got[key] = v
        else:
            extra.append([k, v])
    status = got.get("status", "").strip().lower()
    if status and status not in LIST_STATUS:
        warn.append(f"{r['id']}: status {status!r} is not one a list can set; " +
                    ("only `pg audit` makes a node proved" if status == "proved" else "see --levels"))
        status = ""
    level = got.get("level", "")
    status = status or level_status(level, spec.get("levels") or {}) or "informal"
    origin = ORIGIN_WORDS.get(got.get("origin", "").strip().lower()) or spec.get("origin") or "local"
    decl = got.get("decl", "")
    m = re.search(r"`([^`]+)`", decl)
    decl = m.group(1) if m else (re.split(r"[\s（(,，;；]", decl.strip())[0] if decl.strip() else "")
    if decl and status not in ("open", "library"):  # a name in another project is information, not something to audit here
        extra.insert(0, ["Lean", got["decl"]])
        decl = ""
    if status == "library" and not decl:
        status = "cited"
    if status == "open" and not decl:
        status = "informal"
    e = {"id": r["id"], "title": r["title"] or (got.get("statement") or r["id"]).split("\n")[0][:90],
         "informal": got.get("statement", "") or r["title"], "status": status, "origin": origin,
         "source": got.get("source") or f"{fname}: {r['id']}", "decl": decl, "module": got.get("module", ""),
         "level": re.split(r"[\s（(;；。，,：:]", level.strip())[0][:8] if level.strip() else "",
         "tags": [t for t in re.split(r"[,，、]\s*", got.get("tags", "")) if t], "fields": extra}
    e["digest"] = hashlib.sha256(json.dumps(e, sort_keys=True, ensure_ascii=False).encode()).hexdigest()[:16]
    return e


def list_changes(g: Graph, spec: dict):
    """(new ids, changed ids, vanished ids, entries, warnings) of a registered list against the graph."""
    entries, warn = read_list(g, spec)
    if entries is None:
        return [], [], [], {}, warn
    mine = {v: n["list"] for v, n in g.nodes.items() if n.get("list", {}).get("path") == spec["path"]}
    new = [i for i in entries if i not in g.nodes or (i not in mine and not g.nodes[i].get("list"))]
    changed = [i for i in entries if i in mine and mine[i]["digest"] != entries[i]["digest"]]
    return new, changed, [i for i in mine if i not in entries], entries, warn


def behind_alerts(g: Graph) -> list:
    """The graph is behind a registered list or an imported Lean module."""
    out = []
    for spec in g.d.get("lists", []):
        new, changed, gone, entries, warn = list_changes(g, spec)
        name = spec["path"].replace("../", "")
        if not entries:
            out.append((f"BEHIND {name}: {warn[0] if warn else 'no entries found'}", f"BEHIND {name}：读不到清单（{warn[0] if warn else '没有条目'}）"))
        elif new or changed or gone:
            en = [f"{len(x)} {w} ({id_list(x, 4)})" for x, w in ((new, "new"), (changed, "changed"), (gone, "no longer listed")) if x]
            cn = [f"{w} {len(x)} 条（{id_list(x, 4)}）" for x, w in ((new, "新增"), (changed, "改动"), (gone, "已不在清单里")) if x]
            out.append((f"BEHIND {name}: " + ", ".join(en) + "; run `pg sync` before choosing a route",
                        f"BEHIND {name}：图落后于库，" + "、".join(cn) + "；先运行 `pg sync` 再选路线"))
    mods = [m for m, h in g.d.get("module_imports", {}).items() if file_digest(g.module_path(m)) != h]
    if mods:
        out.append((f"BEHIND {id_list(mods, 4)}: Lean modules changed since they were imported; run `pg sync`",
                    f"BEHIND {id_list(mods, 4)}：这些 Lean 模块导入之后改过；运行 `pg sync`"))
    return out


def apply_list(g: Graph, spec: dict) -> str:
    """Bring the graph up to date with one list. Never touches beliefs, attempts, edges or what the audit found."""
    new, changed, gone, entries, warn = list_changes(g, spec)
    added, updated, adopted, kept = [], [], [], []
    for i in new + changed:
        e = entries[i]
        n = g.nodes.get(i)
        rec = {"path": spec["path"], "digest": e["digest"], "status": e["status"]}
        if n is None:
            n = make_node(g, i, e["status"] if e["status"] in ("cited", "external", "library") else "lemma", e["decl"] or None,
                          e["module"] or None, e["informal"], 0.7, 0.3, 1.0, ",".join(e["tags"]), e["source"], e["status"])
            n["belief"]["unstated"] = True
            g.nodes[i] = n
            added.append(i)
        elif i in new:  # entered by hand before the list was registered: fill the gaps, keep what was written
            n["informal"] = n["informal"] or e["informal"]
            n["provenance"] = n["provenance"] or e["source"]
            adopted.append(i)
            if n["status"] != e["status"]:
                kept.append(f"{i} ({n['status']}, list says {e['status']})")
        else:
            n["informal"], n["provenance"] = e["informal"], e["source"]
            n["tags"] = e["tags"] or n["tags"]
            updated.append(i)
            if n["status"] == n["list"]["status"]:
                n["status"] = e["status"]
            elif n["status"] != e["status"]:
                kept.append(f"{i} ({n['status']}, list says {e['status']})")
        n["origin"] = n.get("origin") if i in adopted and n.get("origin") else e["origin"]
        n["board"] = {**n.get("board", {}), "label": e["title"], "level": e["level"], "fields": e["fields"]}
        n["list"] = rec
    lines = [f"{spec['path']}: {len(entries)} entries; {len(added)} added, {len(updated)} updated, {len(adopted)} already in the graph and now linked"]
    if kept:
        lines.append(f"  status kept as set in the graph: {', '.join(kept[:8])}" + (f" and {len(kept) - 8} more" if len(kept) > 8 else ""))
    if gone:
        lines.append(f"  no longer in the list, left in the graph: {id_list(gone)}")
    lines += [f"  warning: {w}" for w in warn[:8]] + ([f"  ... {len(warn) - 8} more warnings"] if len(warn) > 8 else [])
    return "\n".join(lines)


def import_list(g: Graph, a):
    levels = {}
    for part in [x for x in (a.levels or "").split(",") if x]:
        k, _, v = part.rpartition("=")
        if not k or v not in LIST_STATUS:
            die(f"--levels takes <level>=<status> pairs with a status from {', '.join(LIST_STATUS)}; got {part!r}")
        levels[k.strip()] = v
    for rx in (a.only, a.id_pattern):
        try:
            re.compile(rx or "")
        except re.error as ex:
            die(f"bad pattern {rx!r}: {ex}")
    spec = {"path": os.path.relpath(Path(a.list).resolve(), g.pgdir), "origin": a.origin or "local", "levels": levels,
            "only": a.only, "id_pattern": a.id_pattern}
    entries, warn = read_list(g, spec)
    if not entries:
        die(f"no entries found in {a.list}" + (f": {warn[0]}" if warn else "") + ". Each needs a heading `### <ID> title` or a table row "
            "starting with an ID such as LEM-012 (see --id-pattern)")
    if a.dry_run:
        cnt = {}
        for e in entries.values():
            cnt[(e["origin"], e["status"])] = cnt.get((e["origin"], e["status"]), 0) + 1
        print(f"{len(entries)} entries: " + ", ".join(f"{o} {st} {k}" for (o, st), k in sorted(cnt.items())))
        for e in list(entries.values())[:12]:
            print(f"  {e['id']:14s} {e['status']:9s} {e['level']:8s} {e['title'][:70]}")
        print("\n".join(f"  warning: {w}" for w in warn[:20]))
        print("dry run: nothing was written")
        return
    g.d["lists"] = [x for x in g.d.get("lists", []) if x["path"] != spec["path"]] + [spec]
    print(apply_list(g, spec))
    g.save()


def cmd_sync(a):
    g = Graph.find()
    lists, mods = g.d.get("lists", []), g.d.get("module_imports", {})
    if not lists and not mods:
        print("nothing registered; use `pg import --list <file or folder>` or `pg import --modules A,B` first")
        return
    for spec in lists:
        print(apply_list(g, spec))
    g.save()
    stale = [m for m, h in mods.items() if file_digest(g.module_path(m)) != h]
    if stale:
        if not shutil.which("lake"):
            die("`lake` not found on PATH; Lean modules were not re-imported")
        bad = [m for m, r in lake_build(g, stale).items() if not r[0]]
        if bad:
            print(f"not re-imported because they do not build: {', '.join(bad)}")
        if [m for m in stale if m not in bad]:
            import_modules(g, [m for m in stale if m not in bad])


def cmd_migrate(a):
    """Bring a graph made before 0.3 up to date: origins and cited results."""
    g = Graph.find()
    log = []
    for v, n in g.nodes.items():
        words = [t for t in n.get("tags", []) if t.lower() in ORIGIN_WORDS]
        if words and v != g.root:
            if not n.get("origin"):
                n["origin"] = ORIGIN_WORDS[words[0].lower()]
            n["tags"] = [t for t in n["tags"] if t not in words]
            log.append(f"{v}: origin {n['origin']} (from tag {words[0]})")
        m = re.match(r"^\s*(业内|文献|本地|literature|published|local)\s*[：:]\s*", n.get("provenance", ""), re.I)
        if m:
            n.setdefault("origin", ORIGIN_WORDS[m.group(1).lower()])
            n["provenance"] = n["provenance"][m.end():]
            log.append(f"{v}: source is now {n['provenance'][:60]!r}")
        if n["status"] == "library" and not n.get("lean_decl"):
            if n.get("provenance", "").strip():
                n["status"] = n["kind"] = "cited"
                log.append(f"{v}: library without a Lean name -> cited")
            else:
                log.append(f"{v}: LEFT AS IS, library without a Lean name and without a source; give one with "
                           f"`pg set {v} --status cited --source ...`")
    if g.d.get("pg_version") != VERSION:
        log.append(f"graph version {g.d.get('pg_version', 'unknown')} -> {VERSION}")
        g.d["pg_version"] = VERSION
    print("\n".join(log) if log else "nothing to migrate")
    if a.dry_run:
        print("dry run: nothing was written")
    elif log:
        bak = g.path.with_suffix(".json.bak")
        if bak.exists():  # keep the backup of an earlier migration
            bak = g.path.with_suffix(f".json.bak-{_dt.datetime.now().strftime('%Y%m%d-%H%M%S')}")
        shutil.copy2(g.path, bak)
        g.save()
        print(f"saved; the previous graph is in {bak.name}")


def fmt_p(x: float) -> str:
    return "<0.01" if 0 < x < 0.005 else f"{x:.2f}"


def cmd_budget(a):
    g = Graph.find()
    if a.clear:
        g.d.setdefault("config", {}).pop("budget", None)
        g.save()
    elif a.set is not None:
        if a.set <= 0:
            die("budget must be positive")
        g.d.setdefault("config", {})["budget"] = float(a.set)
        g.save()
    bud = budget_state(g)
    if bud["budget"] is None:
        print(f"budget: not set; {bud['spent']} standard attempts spent; fixed horizon H={g.cfg['H']}")
    else:
        print(f"budget: {bud['budget']}  spent: {bud['spent']}  remaining: {bud['remaining']} (standard attempts)")


def cmd_cap(a):
    """Show or change the cap on items as hard as an open problem; a change must say why."""
    g = Graph.find()
    if a.default:
        g.cfg["hard_cap"] = DEFAULT_CONFIG["hard_cap"]
        g.d.pop("hard_cap_note", None)
        g.save()
    elif a.set is not None:
        if not 0 < a.set < 1:
            die("the cap is a probability strictly between 0 and 1")
        if not (a.reason or "").strip():
            die("changing the cap changes every score of an open problem; say why with --reason")
        g.cfg["hard_cap"] = a.set
        g.d["hard_cap_note"] = {"value": a.set, "reason": a.reason.strip(), "at": now()}
        g.save()
    elif a.reason:
        die("--reason goes with --set")
    c = cap_info(g)
    print(f"hard_cap {c['value']:g}" + (f" (default {c['default']:g}); reason: {c['reason'] or 'NOT GIVEN'}" if c["changed"] else " (default)"))


def cmd_next(a):
    g = Graph.find()
    r = recommend(g, batch=a.batch, seed=a.seed, policy=a.policy, remaining=a.remaining)
    g.d["last_recommendation"] = {"at": now(), **{k: v for k, v in r.items() if k not in ("cheap", "horizons", "alerts_zh")}}
    g.save()
    if a.json:
        print(json.dumps(r, ensure_ascii=False, indent=1, default=list))
        return
    if r["done"]:
        print(r["message"])
        return
    print(f"P(root | current graph) ≈ {fmt_p(r['p_root_graph'])}   with future EXPANDs ≈ {fmt_p(r['p_root_with_expand'])}")
    bud = r["budget"]
    if bud["remaining"] is not None:
        print(f"budget: {bud['spent']} spent, {bud['remaining']} remaining (standard attempts); horizons are budget-aware")
    else:
        print(f"budget: not set ({bud['spent']} spent); fixed horizon H={g.cfg['H']}. Set one with `pg budget --set N`")
    if g.root in hard_items(g):
        c = cap_info(g)
        print(f"open problem: everything that would settle the root alone counts as one chance, capped at {c['value']:g}"
              + (f" (default {c['default']:g}; {c['reason'] or 'no reason given'})" if c["changed"] else ""))
    if r.get("cited") and not r.get("conditional"):
        print(f"taken as given, not audited: {id_list(r['cited'])}; the final theorem needs them in Lean")
    if r["alerts"]:
        print("\nALERTS:")
        for x in r["alerts"]:
            print("  " + x)
    if r["cheap"]:
        print("\nDo these cheap actions first:")
        for act, v, why in r["cheap"][:8]:
            print(f"  {act:9s} {v:6s} {why}")
    print(f"\nRecommended ({a.policy}):")
    for p in r["picks"]:
        tgt = p["target"]
        desc = g.nodes[tgt]["informal"] if tgt in g.nodes else g.edges[tgt]["informal"]
        extra = {k: p[k] for k in ("score", "p_attempt", "importance", "plan_P_sampled", "plan_EC_sampled", "note") if k in p}
        print(f"  {p['action']:9s} {tgt:6s} route {p['plan']}  {extra}  {desc[:70]}")
    if r["routes"]:
        print("\nTop routes (posterior means):")
    for rt in r["routes"]:
        print(f"  P={rt['P']:.3f} E[C]={rt['EC']:.2f} rho={rt['rho']:.3f}  {rt['plan']}")
    if r["key_nodes"]:
        print("\nKey items (Birnbaum importance):  " + ", ".join(f"{k}:{v:.2f}" for k, v in r["key_nodes"] if v > 0))


def cmd_score(a):
    g = Graph.find()
    mc = mc_analysis(g, with_expand=False, seed=1)
    mcx = mc_analysis(g, with_expand=True, seed=2, importance=False)
    g.d["last_score"] = {"at": now(), "p_root_graph": mc["p_root"], "p_root_with_expand": mcx["p_root"],
                         "importance": mc["importance"]}
    g.save()
    print(f"P(root | graph) ≈ {mc['p_root']:.3g}; with expansion ≈ {mcx['p_root']:.3g}")
    for k, v in sorted(mc["importance"].items(), key=lambda kv: -kv[1])[:10]:
        print(f"  {k}: importance {v:.2f}")


def cmd_status(a):
    g = Graph.find()
    print(f"root {g.root}: {g.nodes[g.root]['lean_decl']}  status {g.nodes[g.root]['status']}")
    print(f"{'id':6s} {'status':9s} {'origin':10s} {'P(true)':>7s} {'P(1 try)':>8s} {'P(H)':>6s} {'fails':>5s}  informal")
    hard, used, hidden = hard_items(g), {v for e in g.edges.values() for v in [e["head"], *e["tails"]]}, 0
    for v, n in g.nodes.items():
        if n["status"] == "archived" and not a.all:
            continue
        if "imported" in n.get("tags", []) and not a.all:
            continue
        if n.get("list") and v not in used and not n.get("attempts") and not a.all:
            hidden += 1
            continue
        b = n["belief"]
        ps = f"{'-':>7s} {'-':>8s} {'-':>6s} {'-':>5s}"
        if n["status"] in OPEN_STATES:
            ps = f"{tau_post(b, g.cfg):7.2f} {p_try(g, v, hard):8.2g} {p_within(g, v, hard):6.2g} {b['k']:5.1f}"
        print(f"{v:6s} {n['status']:9s} {origin_of(g, v):10s} {ps}  {'[capped] ' if v in hard and n['status'] in OPEN_STATES else ''}{n['informal'][:60]}")
    if hidden:
        print(f"({hidden} imported results that no step uses yet are hidden; --all shows them)")
    for eid, e in g.edges.items():
        print(f"{eid:6s} {e['glue_status']:9s} {' ∧ '.join(e['tails']) or '⊤'} ⟹ {e['head']}  [{e['strategy']}] {e['informal'][:40]}")
    if g.d.get("final"):
        print(f"\nFinal: {g.d['final']}")


def ui_lang(g: Graph, flag=None) -> str:
    """Language of generated pages: --lang, then the project's setting, then $PG_LANG, then English."""
    lang = flag or g.d.get("config", {}).get("lang") or os.environ.get("PG_LANG", "en")
    return "zh" if str(lang).lower().startswith("zh") else "en"


def cmd_render(a):
    g = Graph.find()
    zh = ui_lang(g, a.lang) == "zh"

    def t(en, cn):
        return cn if zh else en

    r = recommend(g, batch=3, seed=a.seed)
    dp = derived_proved(g)["proved"]
    lines = [t(f"# Proof route map ({now()}, pg {VERSION})", f"# 证明路线图 ROUTEMAP（{now()}，pg {VERSION}）"), ""]
    root = g.nodes[g.root]
    lines += [t(f"**Root** `{root['lean_decl']}`: {root['informal']}", f"**根节点** `{root['lean_decl']}`：{root['informal']}"), ""]
    if r.get("final"):
        lines += [t(f"**The root is proved.** `{g.d['final']['decl']}` was assembled and passed the audit ({g.d['final']['at']}).",
                    f"**根节点已证出。** `{g.d['final']['decl']}` 已组装并通过审计（{g.d['final']['at']}）。"), ""]
    elif r.get("done"):
        lines += [t("**The root is derivable from nodes and glue that Lean has verified.** Run `pg audit` to assemble and audit Final.lean.",
                    "**根节点已可由 Lean 验证过的节点和胶水推出。** 运行 `pg audit` 生成并审计 Final.lean。"), ""]
    else:
        lines += [t(f"- P(prove the root on the current graph) ≈ {fmt_p(r['p_root_graph'])}; counting future EXPAND ≈ {fmt_p(r['p_root_with_expand'])}",
                    f"- P(在当前图上证出根) ≈ {fmt_p(r['p_root_graph'])}；计入将来的 EXPAND ≈ {fmt_p(r['p_root_with_expand'])}"),
                  t("- Last audit: ", "- 上次审计：") + g.d.get("last_audit", {}).get("at", t("never", "从未")), ""]
        if r["alerts"]:
            lines += [t("## Alerts", "## 警报"), ""] + [f"- {x}" for x in r["alerts_zh" if zh else "alerts"]] + [""]
        lines += [t("## Suggested next steps", "## 建议的下一步"), ""]
        for act, v, why in r["cheap"][:6]:
            lines.append(t(f"- (cheap) **{act}** `{v}`: {why}", f"- （廉价）**{act}** `{v}`：{CHEAP_WHY_ZH[act]}"))
        for p in r["picks"]:
            lines.append(f"- **{p['action']}** `{p['target']}`" + t(f", on route {p['plan']}", f"，所在路线 {p['plan']}"))
        lines += ["", t("## Best routes (posterior means)", "## 最好的几条路线（后验均值）"), "",
                  t("| route (fail-first order) | P | E[cost] | P/E[cost] |", "| 路线（先败先试顺序） | P | E[成本] | P/E[成本] |"), "|---|---|---|---|"]
        for rt in r["routes"]:
            lines.append(f"| {' → '.join(rt['plan'])} | {rt['P']:.3f} | {rt['EC']:.2f} | {rt['rho']:.3f} |")
        lines += ["", t("## Key nodes (Birnbaum importance)", "## 关键节点（Birnbaum 重要度）"), ""]
        for k, v in r["key_nodes"]:
            if v > 0:
                lines.append(f"- `{k}`{t(': ', '：')}{v:.2f}")
    lines += ["", t("## Graph", "## 图"), "", "```mermaid", "flowchart BT"]
    style = {"proved": ":::ok", "library": ":::ok", "cited": ":::cit", "refuted": ":::bad", "external": ":::ext", "informal": ":::inf"}
    hard = hard_items(g)
    shown = {v for v, n in g.nodes.items() if n["status"] != "archived" and "imported" not in n.get("tags", [])
             and (not n.get("list") or n.get("attempts"))}
    for eid, e in g.edges.items():
        shown |= {e["head"], *e["tails"]}
    for v in sorted(shown):
        n = g.nodes[v]
        st = n["status"] + ("*" if dp[v] and not is_done(n) else "")
        label = (n["informal"] or n.get("lean_decl") or v)[:40].replace('"', "'")
        lines.append(f'  {v}["{v} {st}<br/>{label}{"<br/>P(H)=" + format(p_within(g, v, hard), ".2f") if n["status"] in OPEN_STATES else ""}"]{style.get(n["status"], "")}')
    for eid, e in g.edges.items():
        mark = "∧" if e["glue_status"] == "verified" else "∧?"
        if e["glue_status"] == "broken":
            mark = "✗"
        lines.append(f'  {eid}(("{eid} {mark}"))')
        lines.append(f"  {eid} --> {e['head']}")
        for tail in e["tails"]:
            lines.append(f"  {tail} --- {eid}")
    lines += ["  classDef ok fill:#d4edda,stroke:#2e7d32", "  classDef bad fill:#f8d7da,stroke:#c62828",
              "  classDef ext fill:#fff3cd,stroke:#b8860b", "  classDef cit fill:#d6e9f8,stroke:#2f7fb8", "  classDef inf fill:#eeeeee,stroke:#888", "```", ""]
    lines += [t("## Nodes", "## 节点"), "",
              t("| id | status | origin | P(true) | P(one try) | failures | statement |", "| id | 状态 | 来源 | P(真) | P(一次) | 失败 | 说明 |"), "|---|---|---|---|---|---|---|"]
    oname = {"problem": t("problem", "问题"), "literature": t("literature", "业内"), "local": t("local", "本地"), "mathlib": "Mathlib"}
    for v in sorted(shown):
        n = g.nodes[v]
        b = n["belief"]
        ps = f"{tau_post(b, g.cfg):.2f} | {p_try(g, v, hard):.2g}{'†' if v in hard else ''} | {b['k']:.1f}" if n["status"] in OPEN_STATES else "– | – | –"
        text = n["informal"][:60].replace("\n", " ").replace("|", "\\|")
        lines.append(f"| {v} | {n['status']} | {oname[origin_of(g, v)]} | {ps} | {text} |")
    if any(v in hard and g.nodes[v]["status"] in OPEN_STATES for v in shown):
        lines += ["", t("† capped: as hard as an open problem.", "† 已封顶：和公开难题一样难。")]
    rest = {}
    for v, n in g.nodes.items():
        if v not in shown and n["status"] != "archived":
            rest.setdefault(origin_of(g, v), []).append(v)
    if rest:
        lines += ["", t("## Available results not used by a step yet", "## 可用但还没有路线用到的结果"), ""]
        lines += [f"- {oname[o]}{t(': ', '：')}{len(vs)} ({id_list(vs, 10)})" for o, vs in sorted(rest.items())]
    recent = [x for x in g.d["attempts"] if x["outcome"] not in ("proved", "found")][-12:]
    if recent:
        lines += ["", t("## Recent failures and lessons", "## 最近的失败和教训"), ""]
        for x in recent:
            lines.append(f"- {x['id']} {x['action']} `{x['target']}` → {x['outcome']}{t(': ', '：')}{x['lesson'] or x['approach'][:80]}")
    (g.pgdir / "ROUTEMAP.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"wrote {g.pgdir / 'ROUTEMAP.md'}")


BOARD_CATEGORY = {"proved": "success", "found": "success", "formalized": "success", "test_pass": "success",
                  "expanded": "info", "partial": "partial", "stuck": "fail", "lean_error": "fail",
                  "glue_failed": "fail", "not_found": "fail", "budget_out": "shelved", "refuted": "refuted",
                  "test_fail": "refuted", "suspect_false": "refuted"}

def board_payload(g: Graph, score: bool = True, seed: int = 0, lang: str = None) -> dict:
    """Everything the board page shows, as one JSON object (see scripts/board_template.html).

    The page holds the interface text in English and Chinese; `lang` only sets which one it opens in.
    """
    bm = g.d.get("board", {})
    scored = bool(score and bm.get("scored", True))
    dp, dc, hard = derived_proved(g), derived_proved(g, cited=True)["proved"], hard_items(g)
    rec, imp = None, {}
    if scored:
        rec = recommend(g, batch=3, seed=seed)
        if not rec.get("done"):
            imp = dict(mc_analysis(g, with_expand=False, seed=1)["importance"])
    groups, order = {}, []
    used = {v for e in g.edges.values() for v in [e["head"], *e["tails"]]}

    def group_of(n):
        if n.get("board", {}).get("group"):
            return n["board"]["group"]
        tags = [t for t in n.get("tags", []) if t != "imported"]
        if tags:
            return tags[0]
        if "imported" in n.get("tags", []):
            return "imported"
        o = origin_of(g, n["id"])
        if o in ("literature", "mathlib"):
            return o
        return "local" if n.get("list") and n["id"] not in used else "main"  # keep the routes apart from the stock of results

    for gr in bm.get("groups", []):
        groups[gr["id"]] = {"id": gr["id"], "label": gr.get("label", gr["id"]), "order": len(order), "note": gr.get("note", "")}
        order.append(gr["id"])
    nodes = []
    for v, n in g.nodes.items():
        gid = group_of(n)
        if gid not in groups:
            groups[gid] = {"id": gid, "label": gid, "order": len(groups), "note": ""}
            if not n.get("board", {}).get("group") and not [t for t in n.get("tags", []) if t != "imported"]:
                groups[gid]["builtin"] = gid  # the page supplies the label in its own language
        b = n.get("belief")
        bo = n.get("board", {})
        label = bo.get("label") or (n.get("informal") or "").split("\n")[0][:90] or (n.get("lean_decl") or v).split(".")[-1]
        belief = None
        if b and scored and n.get("status") in OPEN_STATES | {"refuted", "archived"}:
            belief = {"p_true": round(tau_post(b, g.cfg), 4), "p_one": round(p_try(g, v, hard), 4),
                      "p_h": round(p_within(g, v, hard), 4), "reason": b.get("reason", ""), "unstated": bool(b.get("unstated")),
                      "capped": list(HARD_WHY[hard[v]]) if v in hard else None, "fails": round(b.get("k", 0), 2),
                      "tests": b.get("tests", 0), "s_true": b.get("s_true"), "s_prove": b.get("s_prove")}
        nodes.append({"id": v, "label": label, "kind": n.get("kind", "lemma"), "status": n.get("status", "open"),
                      "level": bo.get("level", ""), "group": gid, "informal": n.get("informal", ""),
                      "decl": n.get("lean_decl") or "", "module": n.get("lean_module") or "",
                      "fields": bo.get("fields", []), "belief": belief,
                      "importance": round(imp[v], 4) if v in imp else None,
                      "origin": origin_of(g, v), "source": n.get("provenance", ""),
                      "derived": bool(dp["proved"].get(v)), "derived_cited": bool(dc.get(v)), "root": v == g.root,
                      "attempt_ids": list(n.get("attempts", [])), "tags": n.get("tags", [])})
    edges = [{"id": eid, "head": e["head"], "tails": list(e["tails"]), "strategy": e.get("strategy", ""),
              "informal": e.get("informal", ""), "glue": e.get("glue_status", "sketch"),
              "decl": e.get("lean_decl") or "", "attempt_ids": list(e.get("attempts", []))}
             for eid, e in g.edges.items()]
    attempts = []
    for x in g.d.get("attempts", []):
        bo = x.get("board", {})
        attempts.append({"id": x["id"], "date": x.get("date", ""), "target": x["target"], "action": x.get("action", ""),
                         "outcome": x.get("outcome", ""),
                         "cat": bo.get("category") or BOARD_CATEGORY.get(x.get("outcome"), "fail"),
                         "label": bo.get("label", ""),
                         "title": bo.get("title", ""), "approach": x.get("approach", ""),
                         "differs": x.get("differs_from", ""), "stuck": x.get("stuck_goal", ""),
                         "lesson": x.get("lesson", ""), "cost": x.get("cost"), "fields": bo.get("fields", [])})
    # attempts that name a target but are not listed on it (older graphs) still show up on the node
    listed = {a for n in nodes for a in n["attempt_ids"]} | {a for e in edges for a in e["attempt_ids"]}
    by_id = {n["id"]: n for n in nodes} | {e["id"]: e for e in edges}
    for a in attempts:
        if a["id"] not in listed and a["target"] in by_id:
            by_id[a["target"]]["attempt_ids"].append(a["id"])
    root_done = bool(dp["proved"].get(g.root))
    recd = None
    if rec and not rec.get("done"):
        recd = {"picks": [{"action": p["action"], "target": p["target"]} for p in rec["picks"]],
                "alerts": rec["alerts"], "alerts_zh": rec["alerts_zh"], "routes": rec["routes"], "cheap": rec["cheap"][:8]}
    bud = budget_state(g, None)
    if rec is None and root_done:  # unscored boards still say whether the final theorem passed
        rec = recommend(g)
    root = g.nodes[g.root]
    return {
        "meta": {"title": bm.get("title", ""), "root_name": root.get("lean_decl") or g.root, "lang": ui_lang(g, lang),
                 "subtitle": bm.get("subtitle", root.get("informal", "")[:80]), "generated": now(),
                 "pg_version": VERSION, "root": g.root, "scored": scored and recd is not None,
                 "final": (rec or {}).get("final"), "cap": {**cap_info(g), "root": g.root in hard} if hard else None,
                 "p_root": rec.get("p_root_graph") if recd else None,
                 "p_root_x": rec.get("p_root_with_expand") if recd else None, "root_done": root_done,
                 "conditional": (rec or {}).get("conditional"), "lists": [Path(x["path"]).name for x in g.d.get("lists", [])],
                 "budget": bud if bud.get("budget") is not None else None,
                 "last_audit": g.d.get("last_audit", {}).get("at"), "expand_default": bm.get("expand_default", [])},
        "groups": sorted(groups.values(), key=lambda x: x["order"]),
        "nodes": nodes, "edges": edges, "attempts": attempts,
        "plans": bm.get("plans", []), "rec": recd,
    }


def render_board(payload: dict) -> str:
    m = payload["meta"]
    tpl = (Path(__file__).resolve().parent / "board_template.html").read_text(encoding="utf-8")
    data = json.dumps(payload, ensure_ascii=False).replace("</", "<\\/")  # cannot close the <script> tag
    title = m["title"] or f"{'AI 证明导航' if m['lang'] == 'zh' else 'AI Proof Navigator'} · {m['root_name']}"
    title = title.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    return tpl.replace("__PG_TITLE__", title, 1).replace("__PG_DATA__", data, 1)


def cmd_board(a):
    g = Graph.find()
    out = Path(a.out) if a.out else g.pgdir / "BOARD.html"
    out.parent.mkdir(parents=True, exist_ok=True)
    payload = board_payload(g, score=not a.no_score, seed=a.seed, lang=a.lang)
    out.write_text(render_board(payload), encoding="utf-8")
    print(f"wrote {out}  ({len(payload['nodes'])} nodes, {len(payload['edges'])} edges, "
          f"{len(payload['attempts'])} attempts); open it in a browser, no server or network needed")


def cmd_failures(a):
    g = Graph.find()
    tags = set()
    if a.id in g.nodes:
        tags = set(g.nodes[a.id].get("tags", [])) - {"imported"}
    related = {a.id} | {v for v, n in g.nodes.items() if tags & set(n.get("tags", []))}
    for x in g.d["attempts"]:
        if x["target"] in related and x["outcome"] not in ("proved", "found", "test_pass"):
            print(f"{x['id']} {x['action']} {x['target']} → {x['outcome']}\n  approach: {x['approach']}\n"
                  f"  stuck: {x['stuck_goal'][:300]}\n  lesson: {x['lesson']}\n")


def _auc(pos, neg):
    if not pos or not neg:
        return None
    return sum((p > q) + 0.5 * (p == q) for p in pos for q in neg) / (len(pos) * len(neg))


def cmd_calib(a):
    """Calibration diagnostics only.  Fitting is disabled since v0.2 (see calibrate())."""
    f = GLOBAL_HOME / "calibration.jsonl"
    rows = []
    if f.exists():
        for l in f.read_text().splitlines():
            if l.strip():
                try:
                    rows.append(json.loads(l))
                except json.JSONDecodeError:
                    pass
    att = [r for r in rows if r.get("type", "attempt") == "attempt"]
    tru = [r for r in rows if r.get("type") == "truth"]
    print(f"{len(att)} attempt outcomes and {len(tru)} truth events in {f}")
    if a.fit:
        print("NOTE: fitting is disabled since pg 0.2. The v0.1 Platt map on attempt success double-counts "
              "false lemmas and cost ~4pp in simulation; a joint fit of P(true) and P(prove|true) that uses the "
              "truth events is planned. Nothing was saved.")
    old = calib_params()
    if any(isinstance(v, dict) and v.get("method") not in ACCEPTED_FIT_METHODS for v in old.values()):
        print(f"NOTE: {GLOBAL_HOME / 'calibration_fit.json'} holds a fit from an older version; it is ignored.")
    if len(att) >= 5:
        ys = [r["success"] for r in att]
        xs = [r["s_prove"] for r in att]
        auc = _auc([x for x, y in zip(xs, ys) if y], [x for x, y in zip(xs, ys) if not y])
        first = [r for r in att if not r.get("k_before")]
        print(f"attempts: success rate {sum(ys) / len(ys):.2f}; mean raw s_prove {sum(xs) / len(xs):.2f}; "
              f"AUC(s_prove) {auc if auc is None else round(auc, 3)}; first attempts {len(first)}")
        if first:
            print(f"  first-attempt success rate {sum(r['success'] for r in first) / len(first):.2f} "
                  f"(compare with mean raw s_prove of those: {sum(r['s_prove'] for r in first) / len(first):.2f})")
        if auc is not None and auc < 0.6:
            print("  WARNING: AUC < 0.6, raw s_prove has little ranking signal")
    else:
        print("too few attempt outcomes for diagnostics")
    # truth: latest event per (project, target); proved => true, refuted/test_fail => false
    last = {}
    for r in tru:
        last[(r.get("project"), r.get("target"))] = r
    t_pos = [r["s_true"] for r in last.values() if r["event"] == "proved" and r.get("s_true") is not None]
    t_neg = [r["s_true"] for r in last.values() if r["event"] in ("refuted", "test_fail") and r.get("s_true") is not None]
    if t_pos or t_neg:
        auc_t = _auc(t_pos, t_neg)
        n = len(t_pos) + len(t_neg)
        print(f"truth: {len(t_pos)} lemmas proved, {len(t_neg)} refuted/failed a test; observed true rate "
              f"{len(t_pos) / n:.2f} vs mean raw s_true {(sum(t_pos) + sum(t_neg)) / n:.2f}; "
              f"AUC(s_true) {auc_t if auc_t is None else round(auc_t, 3)}")


# ---------------------------------------------------------------- CLI

def main(argv=None):
    p = argparse.ArgumentParser(prog="pg", description="ai-proof-navigator: proof route graph for Lean 4")
    p.add_argument("--version", action="version", version=VERSION)
    sub = p.add_subparsers(dest="cmd", required=True)

    s = sub.add_parser("init", help="create proofgraph/ with a root theorem")
    s.add_argument("--lean-root", required=True, help="Lake project directory")
    s.add_argument("--module-prefix", required=True, help="module/namespace prefix for pg files, e.g. MyProj.PG")
    s.add_argument("--root-decl", required=True, help="Lean declaration of the target theorem")
    s.add_argument("--root-module", required=True, help="module containing it")
    s.add_argument("--informal", default="")
    s.add_argument("--s-true", type=float, default=0.95)
    s.add_argument("--s-prove", type=float, default=0.05)
    s.add_argument("--cost", type=float, default=5.0)
    s.add_argument("--tags", default="")
    s.add_argument("--imports", default=None, help="comma-separated default imports for generated files")
    s.add_argument("--budget", type=float, default=None, help="total budget in standard attempts")
    s.add_argument("--lang", choices=["en", "zh"], help="default language of ROUTEMAP.md and BOARD.html for this project")
    s.add_argument("--open-problem", choices=["yes", "no"], help="is the target an unsolved problem? yes caps the root and everything as hard as it")
    s.add_argument("--force", action="store_true")
    s.set_defaults(fn=cmd_init)

    s = sub.add_parser("add-node", help="add a proposition (writes a sorry stub when --stmt is given)")
    s.add_argument("--id")
    s.add_argument("--stmt", help="Lean statement (type) of the new lemma")
    s.add_argument("--decl", help="existing Lean declaration instead of --stmt")
    s.add_argument("--module")
    s.add_argument("--imports", default="", help="extra imports for the stub")
    s.add_argument("--kind", default="lemma", choices=["lemma", "cited", "external", "library", "target"],
                   help="cited: proved elsewhere, taken as given for scoring; external: an outside claim you do not rely on yet; library: a named Lean theorem")
    s.add_argument("--informal", default="")
    s.add_argument("--s-true", type=float)
    s.add_argument("--s-prove", type=float)
    s.add_argument("--reason", default="", help="why these confidences")
    s.add_argument("--origin", choices=ORIGINS, help="where the statement comes from (default: from the kind)")
    s.add_argument("--vs-root", choices=["weaker", "equivalent", "stronger"], help="strength compared with the root")
    s.add_argument("--open-problem", choices=["yes", "no"], help="is this statement itself a known unsolved problem?")
    s.add_argument("--cost", type=float, default=1.0)
    s.add_argument("--tags", default="")
    s.add_argument("--testable", action="store_true", help="has computable small cases")
    s.add_argument("--source", "--provenance", dest="provenance", default="", help="reference: paper, theorem number, link, file")
    s.add_argument("--no-check", action="store_true")
    s.add_argument("--force", action="store_true")
    s.set_defaults(fn=cmd_add_node)

    s = sub.add_parser("add-edge", help="add a proof step: tails together imply head (writes a glue stub)")
    s.add_argument("--id")
    s.add_argument("--head", required=True)
    s.add_argument("--tails", default="")
    s.add_argument("--strategy", default="reduction")
    s.add_argument("--informal", default="")
    s.add_argument("--decl", help="existing glue theorem instead of generating a stub")
    s.add_argument("--module")
    s.add_argument("--s-glue", type=float)
    s.add_argument("--cost", type=float, default=0.3)
    s.add_argument("--provenance", default="")
    s.add_argument("--force", action="store_true")
    s.set_defaults(fn=cmd_add_edge)

    s = sub.add_parser("set", help="edit fields of a node or edge")
    s.add_argument("id")
    s.add_argument("--status", choices=["open", "informal", "cited", "external", "library", "refuted", "archived"])
    s.add_argument("--source", help="reference for a cited result")
    s.add_argument("--origin", choices=ORIGINS)
    s.add_argument("--vs-root", choices=["weaker", "equivalent", "stronger"])
    s.add_argument("--open-problem", choices=["yes", "no"])
    s.add_argument("--glue-status", choices=["sketch", "broken"])
    s.add_argument("--searched", action="store_true")
    s.add_argument("--testable", choices=["yes", "no"])
    s.add_argument("--cost", type=float)
    s.add_argument("--informal")
    s.add_argument("--tags")
    s.add_argument("--decl")
    s.add_argument("--module")
    s.set_defaults(fn=cmd_set)

    s = sub.add_parser("cap", help="show or change the cap for items as hard as an open problem")
    s.add_argument("--set", type=float)
    s.add_argument("--reason", help="why the default does not fit; required with --set, shown on the board")
    s.add_argument("--default", action="store_true", help="back to the default")
    s.set_defaults(fn=cmd_cap)

    s = sub.add_parser("elicit", help="(re)set confidence; --critic averages in an independent review")
    s.add_argument("id")
    s.add_argument("--s-true", type=float, required=True)
    s.add_argument("--s-prove", type=float, required=True)
    s.add_argument("--cost", type=float)
    s.add_argument("--critic", action="store_true")
    s.add_argument("--reason", required=True, help="why these numbers; required")
    s.add_argument("--vs-root", choices=["weaker", "equivalent", "stronger"], help="strength compared with the root")
    s.set_defaults(fn=cmd_elicit)

    s = sub.add_parser("log", help="record an action and its outcome; updates beliefs")
    s.add_argument("target")
    s.add_argument("--action", required=True, choices=["SEARCH", "TEST", "FORMALIZE", "GLUE", "ATTEMPT", "EXPAND"])
    s.add_argument("--outcome", required=True, choices=OUTCOMES)
    s.add_argument("--cost", type=float, default=1.0)
    s.add_argument("--approach", default="")
    s.add_argument("--differs-from", default="")
    s.add_argument("--stuck-goal", default="")
    s.add_argument("--lesson", default="")
    s.set_defaults(fn=cmd_log)

    s = sub.add_parser("audit", help="build, check axioms/sorry/fingerprints, verify glue, assemble Final")
    s.set_defaults(fn=cmd_audit)

    s = sub.add_parser("import", help="import theorems of Lean modules, or a Markdown/JSON list of results, as nodes")
    s.add_argument("--modules", help="comma-separated Lean modules of this project")
    s.add_argument("--list", help="a .md or .json file, or a folder of them; registered, so that `pg next` warns when it moves ahead")
    s.add_argument("--origin", choices=ORIGINS, help="origin of the entries that do not say (default local)")
    s.add_argument("--levels", help="status for each level used in the list, e.g. 'A=cited,B=external,draft=informal' (longest prefix wins)")
    s.add_argument("--only", help="import only ids matching this regular expression")
    s.add_argument("--id-pattern", help="regular expression of an id (default: letters, dashes and a final number, like LEM-012)")
    s.add_argument("--dry-run", action="store_true", help="show what would be imported")
    s.set_defaults(fn=cmd_import)

    s = sub.add_parser("sync", help="bring the graph up to date with the registered lists and imported Lean modules")
    s.set_defaults(fn=cmd_sync)

    s = sub.add_parser("migrate", help="update a graph made before 0.3 (origins, cited results)")
    s.add_argument("--dry-run", action="store_true")
    s.set_defaults(fn=cmd_migrate)

    s = sub.add_parser("next", help="recommend next action(s)")
    s.add_argument("--batch", type=int, default=1)
    s.add_argument("--seed", type=int)
    s.add_argument("--json", action="store_true")
    s.add_argument("--policy", default="mc", choices=["mc", "plan", "ts"],
                   help="mc: max P-gain per cost (default); plan: best route fail-first; ts: Thompson sampling")
    s.add_argument("--remaining", type=float, default=None,
                   help="remaining budget in standard attempts (overrides `pg budget`)")
    s.set_defaults(fn=cmd_next)

    s = sub.add_parser("budget", help="show or set the total budget (standard attempts); enables budget-aware horizons")
    s.add_argument("--set", type=float)
    s.add_argument("--clear", action="store_true")
    s.set_defaults(fn=cmd_budget)

    s = sub.add_parser("score", help="Monte Carlo P(root) and importance")
    s.set_defaults(fn=cmd_score)

    s = sub.add_parser("status", help="table of nodes and edges")
    s.add_argument("--all", action="store_true")
    s.set_defaults(fn=cmd_status)

    s = sub.add_parser("render", help="write proofgraph/ROUTEMAP.md")
    s.add_argument("--seed", type=int, default=0)
    s.add_argument("--lang", choices=["en", "zh"], help="page language (default: project setting, $PG_LANG, then en)")
    s.set_defaults(fn=cmd_render)

    s = sub.add_parser("board", help="write proofgraph/BOARD.html: interactive, self-contained view of the graph")
    s.add_argument("--out", help="output path (default proofgraph/BOARD.html)")
    s.add_argument("--no-score", action="store_true", help="skip Monte Carlo scoring (faster; no probabilities shown)")
    s.add_argument("--seed", type=int, default=0)
    s.add_argument("--lang", choices=["en", "zh"], help="language the page opens in (default: project setting, $PG_LANG, then en)")
    s.set_defaults(fn=cmd_board)

    s = sub.add_parser("failures", help="show failure diagnostics for a node and same-tag nodes")
    s.add_argument("id")
    s.set_defaults(fn=cmd_failures)

    s = sub.add_parser("calib", help="calibration diagnostics across projects (fitting disabled since 0.2)")
    s.add_argument("--fit", action="store_true")
    s.set_defaults(fn=cmd_calib)

    a = p.parse_args(argv)
    if a.cmd == "audit" or (a.cmd == "import" and a.modules) or (a.cmd == "add-node" and getattr(a, "stmt", None) and not a.no_check):
        if not shutil.which("lake"):
            die("`lake` not found on PATH (install elan)")
    a.fn(a)


if __name__ == "__main__":
    main()
