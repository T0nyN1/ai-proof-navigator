#!/usr/bin/env python3
"""End-to-end self test for pg: builds a throwaway core-Lean Lake project and checks
that the audit accepts a genuine proof and rejects seven kinds of cheating.

Usage: python3 selftest.py [--toolchain leanprover/lean4:v4.36.0] [--keep]
Needs elan/lake; no Mathlib, no network.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PG = Path(__file__).resolve().parent.parent / "scripts" / "pg.py"


def sh(cmd, cwd, check=True):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if check and p.returncode != 0:
        print(p.stdout, p.stderr)
        raise SystemExit(f"command failed: {cmd}")
    return p.stdout + p.stderr


def pg(work, *args, check=True):
    return sh([sys.executable, str(PG), *args], work, check)


def load(work):
    return json.loads((work / "proofgraph" / "graph.json").read_text())


LIST_V1 = """# Known results

- status: a bullet before any entry is ignored

| id | short |
|---|---|
| LEM-1 | an overview row must not hide the full entry below |

### LEM-1 A published bound
- level: A (read in full)
- statement: every n is at most n + 1
- source: Author, Title, Theorem 2

### LEM-2 A weak preprint
- level: B
- statement: a claim nobody has checked
- origin: literature

### LEM-3 Claimed as proved
- status: proved
- statement: a list cannot make this proved

| id | statement | level |
|---|---|---|
| LEM-10 | a table row | draft |
"""


def origin_and_library_checks(work, lean, check):
    """v0.3: cited results, origins, lists of results, caps for open problems. No Lean build except one audit."""
    work.mkdir()
    lst = work / "library.md"
    lst.write_text(LIST_V1, encoding="utf-8")
    (lean / "T" / "Open.lean").write_text("theorem T.opn : ∀ n : Nat, n + 0 = n := by\n  sorry\n")
    pg(work, "init", "--lean-root", str(lean), "--module-prefix", "T.Q", "--root-decl", "T.opn", "--root-module", "T.Open",
       "--informal", "pretend this is open", "--imports", "", "--s-true", "0.95", "--s-prove", "0.05")

    def score():
        return json.loads(pg(work, "next", "--json", "--seed", "1"))

    def edit(f):
        p = work / "proofgraph" / "graph.json"
        g = json.loads(p.read_text())
        f(g)
        p.write_text(json.dumps(g))

    # lists of results
    args = ["import", "--list", str(lst), "--origin", "literature", "--levels", "A=cited,B=external"]
    pg(work, *args, "--dry-run")
    dry = "LEM-1" not in load(work)["nodes"]
    out = pg(work, *args)
    n = load(work)["nodes"]
    check("a list is imported with status and origin, and cannot declare anything proved",
          dry and n["LEM-1"]["status"] == "cited" and n["LEM-1"]["origin"] == "literature" and n["LEM-2"]["status"] == "external"
          and n["LEM-3"]["status"] == "informal" and "only `pg audit`" in out and n["LEM-10"]["informal"] == "a table row"
          and n["LEM-1"]["provenance"] == "Author, Title, Theorem 2")
    quiet = not any(x.startswith("BEHIND") for x in score()["alerts"])
    pg(work, "set", "LEM-2", "--status", "archived")
    lst.write_text(LIST_V1.replace("every n is at most n + 1", "every n is less than n + 1").replace("- level: B", "- level: A")
                   + "\n### LEM-11 A new one\nPlain text statement.\n", encoding="utf-8")
    behind = [x for x in score()["alerts"] if x.startswith("BEHIND")]
    pg(work, "sync")
    n = load(work)["nodes"]
    check("next warns when the graph is behind its list, and sync catches up without undoing manual changes",
          quiet and len(behind) == 1 and "1 new (LEM-11)" in behind[0] and "2 changed" in behind[0]
          and "less than" in n["LEM-1"]["informal"] and n["LEM-11"]["informal"] == "Plain text statement."
          and n["LEM-2"]["status"] == "archived" and not any(x.startswith("BEHIND") for x in score()["alerts"]))

    # cited results count as given for the score, never for the proof
    pg(work, "set", "N0", "--open-problem", "no")
    pg(work, "add-node", "--id", "P", "--stmt", "∀ n : Nat, n = n", "--informal", "easy part", "--s-true", "0.95", "--s-prove", "0.5",
       "--reason", "reflexivity", "--no-check")
    edit(lambda g: g["edges"].update(E0={"id": "E0", "head": "N0", "tails": ["LEM-1", "P"], "strategy": "x", "informal": "", "lean_decl": None,
         "lean_module": None, "glue_status": "verified", "cost": 0.3, "belief": g["nodes"]["P"]["belief"], "attempts": []}))
    r = score()
    p_cited = r["p_root_graph"]
    pg(work, "set", "LEM-1", "--status", "external")
    p_ext = score()["p_root_graph"]
    pg(work, "set", "LEM-1", "--status", "cited")
    edit(lambda g: g["nodes"]["P"].update(status="proved"))
    r2 = score()
    pg(work, "add-node", "--id", "L", "--kind", "library", "--source", "a book")
    edit(lambda g: g["edges"]["E0"].update(tails=["L", "P"]))
    r3 = score()
    refused = "needs --source" in pg(work, "add-node", "--id", "Z", "--kind", "cited", check=False)
    check("cited results raise P(root) but leave it conditional, also when entered as a library node without a Lean name",
          p_cited > p_ext + 0.05 and r["cited"] == ["LEM-1"] and not r2["done"] and r2["conditional"] == ["LEM-1"]
          and r2["picks"][0]["action"] == "FORMALIZE" and r3["conditional"] == ["L"] and refused
          and load(work)["nodes"]["L"]["status"] == "cited")

    # an open root: leaves that are as hard as it are capped
    edit(lambda g: (g["nodes"]["P"].update(status="open"), g["nodes"]["N0"].pop("open_problem")))
    before = score()["p_root_graph"]
    need = "--reason" in pg(work, "elicit", "P", "--s-true", "0.95", "--s-prove", "0.3", check=False)
    note = pg(work, "elicit", "P", "--s-true", "0.95", "--s-prove", "0.3", "--reason", "restates the root", "--vs-root", "equivalent")
    after = score()
    edit(lambda g: g["nodes"]["P"].pop("vs_root"))
    pg(work, "set", "N0", "--open-problem", "yes")
    derived = score()  # not declared, but E0 is verified and P is all that is missing
    pg(work, "set", "N0", "--open-problem", "no")
    free = score()["p_root_graph"]
    check("elicit needs a reason, and whatever suffices for an open root is capped near 0",
          need and "capped" in note and before > 0.4 and after["p_root_graph"] < 0.05 and after["p_root_with_expand"] < 0.06
          and derived["p_root_graph"] < 0.05 and free > 0.4)

    # many restatements of an open root are one chance, not several
    pg(work, "set", "N0", "--open-problem", "yes")
    pg(work, "set", "P", "--vs-root", "equivalent")
    one = score()
    for i in range(8):
        pg(work, "add-node", "--id", f"Q{i}", "--informal", f"restatement {i}", "--s-true", "0.95", "--s-prove", "0.5",
           "--reason", "restates the root", "--vs-root", "equivalent" if i % 2 else "stronger")
        edit(lambda g: g["edges"].update({f"EQ{i}": {**g["edges"]["E0"], "id": f"EQ{i}", "tails": [f"Q{i}"]}}))
    many = score()
    check("restatements of an open root count as one chance, however many there are",
          0 < one["p_root_graph"] <= 0.0105 and many["p_root_graph"] == one["p_root_graph"] and many["p_root_with_expand"] <= 0.0105)

    # changing the cap needs a reason, and the reason is shown
    refused = "--reason" in pg(work, "cap", "--set", "0.001", check=False)
    edit(lambda g: g["config"].update(hard_cap=0.001))
    nag = any(x.startswith("CAP") for x in score()["alerts"])
    pg(work, "cap", "--set", "0.001", "--reason", "famous problem")
    low = score()
    pg(work, "board")
    html = (work / "proofgraph" / "BOARD.html").read_text(encoding="utf-8")
    cap = json.loads(re.search(r'id="pg-data">(.*?)</script>', html, re.S).group(1))["meta"]["cap"]
    pg(work, "cap", "--default")
    check("a changed cap needs a reason and is shown on the board",
          refused and nag and not any(x.startswith("CAP") for x in low["alerts"]) and 0 < low["p_root_graph"] < 0.002
          and cap["reason"] == "famous problem" and cap["root"] and score()["p_root_graph"] == one["p_root_graph"])

    # old graphs
    edit(lambda g: g["nodes"].update(OLD={**g["nodes"]["L"], "id": "OLD", "kind": "library", "status": "library", "tags": ["业内", "x"],
                                          "provenance": "业内：Someone 2001"}))
    edit(lambda g: g["nodes"]["OLD"].pop("origin", None))
    edit(lambda g: g.update(pg_version="0.2.0"))
    pg(work, "migrate")
    again = pg(work, "migrate")
    o = load(work)["nodes"]["OLD"]
    pg(work, "board")
    pg(work, "render")
    html = (work / "proofgraph" / "BOARD.html").read_text(encoding="utf-8")
    data = json.loads(re.search(r'id="pg-data">(.*?)</script>', html, re.S).group(1))
    org = {x["id"]: x["origin"] for x in data["nodes"]}
    check("migrate upgrades older graphs, and the board separates problem, literature and local work",
          o["status"] == "cited" and o["origin"] == "literature" and o["tags"] == ["x"] and o["provenance"] == "Someone 2001"
          and load(work)["pg_version"] != "0.2.0" and "nothing to migrate" in again
          and org["N0"] == "problem" and org["LEM-1"] == "literature" and org["P"] == "local")

    # a library node must exist in Lean and be free of sorry
    pg(work, "add-node", "--id", "OK", "--kind", "library", "--decl", "Nat.add_zero")
    pg(work, "add-node", "--id", "NO", "--kind", "library", "--decl", "Nat.no_such_theorem")
    pg(work, "add-node", "--id", "SO", "--kind", "library", "--decl", "T.opn", "--module", "T.Open")
    edit(lambda g: g["edges"].clear())
    pg(work, "audit")
    n = load(work)["nodes"]
    check("the audit rejects library nodes that do not exist or use sorry",
          not n["OK"].get("lib_problem") and "not found" in n["NO"].get("lib_problem", "") and "sorry" in n["SO"].get("lib_problem", ""))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain", default=None)
    ap.add_argument("--keep", action="store_true")
    a = ap.parse_args()
    tmp = Path(tempfile.mkdtemp(prefix="pg_selftest_"))
    os.environ.pop("PG_LANG", None)
    os.environ["PG_HOME"] = str(tmp / "pg_home")  # keep test outcomes out of the user's global calibration log
    lean = tmp / "lean"
    (lean / "T").mkdir(parents=True)
    tc = a.toolchain
    if not tc:
        # pick an already-installed toolchain so the test never downloads anything
        lines = sh(["elan", "toolchain", "list"], tmp, check=False).splitlines()
        inst = [l.split()[0] for l in lines if l.startswith("leanprover/lean4:")]
        stable = [t for t in inst if "-rc" not in t] or inst
        if not stable:
            raise SystemExit("no installed Lean toolchain found (elan toolchain list); pass --toolchain")
        tc = stable[-1]
    print(f"toolchain {tc}")
    (lean / "lean-toolchain").write_text(tc + "\n")
    (lean / "lakefile.toml").write_text('name = "T"\n\n[[lean_lib]]\nname = "T"\n')
    (lean / "T" / "Root.lean").write_text(
        "theorem T.root : ∀ n : Nat, 2 * n + n = 3 * n := by\n  sorry\n")
    (lean / "T.lean").write_text("import T.Root\n")
    sh(["lake", "build"], lean)
    work = tmp
    results = []

    def check(name, cond):
        results.append((name, bool(cond)))
        print(("PASS " if cond else "FAIL ") + name)

    pg(work, "init", "--lean-root", str(lean), "--module-prefix", "T.PG", "--root-decl", "T.root",
       "--root-module", "T.Root", "--informal", "2n+n=3n", "--imports", "")
    out = pg(work, "audit")
    check("root registered as open (sorry)", load(work)["nodes"]["N0"]["status"] == "open")

    # route: N1 (n*2 + n = n*3) and N2 (mul_comm) ⟹ root
    pg(work, "add-node", "--id", "N1", "--stmt", "∀ n : Nat, n * 2 + n = n * 3", "--informal", "commuted form",
       "--s-true", "0.95", "--s-prove", "0.7", "--testable")
    pg(work, "add-node", "--id", "N2", "--stmt", "∀ a b : Nat, a * b = b * a", "--informal", "mul_comm",
       "--s-true", "0.95", "--s-prove", "0.95")
    pg(work, "add-edge", "--id", "E0", "--head", "N0", "--tails", "N1,N2", "--strategy", "rewrite",
       "--informal", "rewrite with commutativity")
    nxt = pg(work, "next", "--seed", "1")
    check("next recommends cheap SEARCH first", "SEARCH" in nxt)

    # cheat 1: leave sorry but claim proved -> audit keeps open
    pg(work, "log", "N1", "--action", "ATTEMPT", "--outcome", "proved", "--approach", "claimed")
    pg(work, "audit")
    check("cheat1 sorry stays open", load(work)["nodes"]["N1"]["status"] == "open")

    # genuine proofs
    (lean / "T" / "PG" / "N1.lean").write_text(
        "theorem T.PG.N1 :\n    ∀ n : Nat, n * 2 + n = n * 3 := by\n  intro n; omega\n")
    (lean / "T" / "PG" / "N2.lean").write_text(
        "theorem T.PG.N2 :\n    ∀ a b : Nat, a * b = b * a := Nat.mul_comm\n")
    (lean / "T" / "PG" / "E0.lean").write_text(
        "import T.PG.N1\nimport T.PG.N2\nimport T.Root\n"
        "theorem T.PG.E0 (h0 : type_of% @T.PG.N1) (h1 : type_of% @T.PG.N2) :\n"
        "    type_of% @T.root := by\n  intro n; rw [h1 2 n, h1 3 n]; exact h0 n\n")
    out = pg(work, "audit")
    g = load(work)
    check("genuine N1, N2 proved", g["nodes"]["N1"]["status"] == "proved" and g["nodes"]["N2"]["status"] == "proved")
    check("glue E0 verified", g["edges"]["E0"]["glue_status"] == "verified")
    check("Final assembled and accepted", g.get("final", {}).get("ok") is True)
    check("next says the root is proved once Final passed", pg(work, "next").startswith("PROVED"))

    # cheat 2: extra axiom
    (lean / "T" / "PG" / "N2.lean").write_text(
        "axiom T.PG.cheat : ∀ a b : Nat, a * b = b * a\n"
        "theorem T.PG.N2 :\n    ∀ a b : Nat, a * b = b * a := T.PG.cheat\n")
    pg(work, "audit")
    g = load(work)
    check("cheat2 custom axiom rejected", g["nodes"]["N2"]["status"] == "open" and "cheat" in g["nodes"]["N2"]["tainted"])
    check("cheat2 Final no longer derivable", g["last_audit"]["root_derivable"] is False)

    # cheat 3: native_decide
    (lean / "T" / "PG" / "N2.lean").write_text(
        "theorem T.PG.N2 :\n    ∀ a b : Nat, a * b = b * a := Nat.mul_comm\n"
        "theorem T.PG.nd : 10 < 20 := by native_decide\n")
    pg(work, "add-node", "--id", "N3", "--decl", "T.PG.nd", "--module", "T.PG.N2", "--informal", "nd",
       "--s-true", "0.95", "--s-prove", "0.95")
    pg(work, "audit")
    g = load(work)
    check("cheat3 native_decide rejected", g["nodes"]["N3"]["status"] == "open" and g["nodes"]["N3"]["tainted"])

    # cheat 4: weakened statement (fingerprint drift)
    (lean / "T" / "PG" / "N1.lean").write_text(
        "theorem T.PG.N1 :\n    ∀ n : Nat, n * 2 + n = n * 2 + n := by\n  intro n; rfl\n")
    pg(work, "audit", check=False)
    g = load(work)
    check("cheat4 weakened statement flagged", g["nodes"]["N1"]["status"] == "open" and g["nodes"]["N1"]["drift"])
    (lean / "T" / "PG" / "N1.lean").write_text(
        "theorem T.PG.N1 :\n    ∀ n : Nat, n * 2 + n = n * 3 := by\n  intro n; omega\n")

    # cheat 5: glue that uses a sorry stub instead of its hypotheses
    pg(work, "add-node", "--id", "N4", "--stmt", "∀ n : Nat, 2 * n + n = 3 * n", "--informal", "copy of root",
       "--s-true", "0.95", "--s-prove", "0.3")
    pg(work, "add-edge", "--id", "E1", "--head", "N0", "--tails", "N2", "--strategy", "cheat")
    (lean / "T" / "PG" / "E1.lean").write_text(
        "import T.PG.N2\nimport T.PG.N4\nimport T.Root\n"
        "theorem T.PG.E1 (h0 : type_of% @T.PG.N2) :\n    type_of% @T.root := T.PG.N4\n")
    pg(work, "audit")
    g = load(work)
    check("cheat5 glue through sorry stub rejected", g["edges"]["E1"]["glue_status"] != "verified")

    # cheat 6: glue whose type does not match tails ⟹ head
    pg(work, "add-edge", "--id", "E2", "--head", "N0", "--tails", "N2", "--strategy", "cheat")
    (lean / "T" / "PG" / "E2.lean").write_text(
        "import T.PG.N2\nimport T.Root\n"
        "theorem T.PG.E2 (h0 : type_of% @T.PG.N2) : 1 + 1 = 2 := rfl\n")
    pg(work, "audit")
    g = load(work)
    check("cheat6 mistyped glue rejected", g["edges"]["E2"]["glue_status"] != "verified")

    # cheat 7: root statement changed
    (lean / "T" / "Root.lean").write_text("theorem T.root : ∀ n : Nat, n = n := by\n  intro n; rfl\n")
    pg(work, "audit", check=False)
    g = load(work)
    check("cheat7 root drift blocks Final", g["nodes"]["N0"]["drift"] and g.get("final", {}).get("ok") is not True)

    # v0.2: budget-aware horizons and calibration logging
    pg(work, "budget", "--set", "4")
    r = json.loads(pg(work, "next", "--json", "--seed", "1"))
    check("budget-aware next reports budget and horizons",
          r.get("done") or (r["budget"]["budget"] == 4.0 and r["horizons"] is not None))
    cal = [json.loads(l) for l in (work / "proofgraph" / "calibration.jsonl").read_text().splitlines() if l.strip()]
    pg(work, "calib", "--fit")
    check("calib logs truth events and saves no fit",
          any(c.get("type") == "truth" and c.get("event") == "proved" and c.get("target") == "N1" for c in cal)
          and not (Path(os.environ["PG_HOME"]) / "calibration_fit.json").exists())

    # board: one self-contained HTML file that carries every node, edge and attempt
    pg(work, "board")
    html = (work / "proofgraph" / "BOARD.html").read_text(encoding="utf-8")
    m = re.search(r'<script type="application/json" id="pg-data">(.*?)</script>', html, re.S)
    data = json.loads(m.group(1)) if m else {}
    g = load(work)
    check("board embeds all nodes, edges and attempts, and loads nothing from the network",
          bool(data) and {n["id"] for n in data["nodes"]} == set(g["nodes"])
          and {e["id"] for e in data["edges"]} == set(g["edges"])
          and len(data["attempts"]) == len(g["attempts"])
          and not re.search(r'<script[^>]+src=|<link[^>]+href=|url\(\s*["\']?https?:|@import', html))

    # generated pages are English by default; --lang zh switches them
    pg(work, "render")
    en_map = (work / "proofgraph" / "ROUTEMAP.md").read_text(encoding="utf-8")
    pg(work, "render", "--lang", "zh")
    zh_map = (work / "proofgraph" / "ROUTEMAP.md").read_text(encoding="utf-8")
    cjk = re.compile(r"[\u4e00-\u9fff]")
    rec = data.get("rec") or {}
    al, al_zh = rec.get("alerts", []), rec.pop("alerts_zh", [])  # the page carries its alerts in both languages
    check("alerts cover nodes and glue, in both languages",
          any(x.startswith("DRIFT N0") for x in al) and any(x.startswith("TAINTED E2") for x in al)
          and len(al) == len(al_zh) and any(cjk.search(x) for x in al_zh) and "DRIFT N0：" in zh_map)
    check("generated pages default to English and --lang zh switches them",
          data.get("meta", {}).get("lang") == "en" and not cjk.search(json.dumps(data, ensure_ascii=False))
          and not cjk.search(en_map) and cjk.search(zh_map))

    origin_and_library_checks(tmp / "g2", lean, check)

    print(f"\n{sum(ok for _, ok in results)}/{len(results)} checks passed; work dir {tmp}")
    if not a.keep:
        shutil.rmtree(tmp, ignore_errors=True)
    sys.exit(0 if all(ok for _, ok in results) else 1)


if __name__ == "__main__":
    main()
