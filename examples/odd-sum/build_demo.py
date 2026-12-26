#!/usr/bin/env python3
"""Build the public demo: a scripted proof session on a tiny core-Lean target.

Target: 1 + 3 + ... + (2n-1) = n^2, stated as `Demo.oddSum n = n * n`.
Three routes are tried. The induction route is proved for real and passes `pg audit`
(no sorry, standard axioms, assembled Final theorem). The doubling route is left open after a
failed attempt, and a tempting off-by-one recurrence fails a small-case test and is then refuted in Lean.
The attempt records are scripted to show the workflow; every "proved" status comes from the audit.

Usage: python3 build_demo.py [--work DIR] [--toolchain leanprover/lean4:v4.36.0]
Writes BOARD_midway.html (before the final proof) and BOARD.html next to this script.
Needs elan/lake; no Mathlib, no network. Does not touch your calibration log.
"""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PG = HERE.parent.parent / "scripts" / "pg.py"


def sh(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if p.returncode != 0:
        print(p.stdout, p.stderr)
        raise SystemExit(f"command failed: {' '.join(map(str, cmd))}")
    return p.stdout


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", help="work directory (default: a fresh temporary one, removed afterwards)")
    ap.add_argument("--toolchain")
    a = ap.parse_args()
    work = Path(a.work).resolve() if a.work else Path(tempfile.mkdtemp(prefix="pg_demo_"))
    work.mkdir(parents=True, exist_ok=True)
    os.environ.pop("PG_LANG", None)
    os.environ["PG_HOME"] = str(work / "pg_home")  # keep demo outcomes out of the global calibration log

    def pg(*args):
        return sh([sys.executable, str(PG), *args], work)

    lean = work / "lean"
    (lean / "Demo").mkdir(parents=True, exist_ok=True)
    tc = a.toolchain
    if not tc:
        lines = sh(["elan", "toolchain", "list"], work).splitlines()
        inst = [l.split()[0] for l in lines if l.startswith("leanprover/lean4:")]
        stable = [t for t in inst if "-rc" not in t] or inst
        if not stable:
            raise SystemExit("no installed Lean toolchain (elan toolchain list); pass --toolchain")
        tc = stable[-1]
    (lean / "lean-toolchain").write_text(tc + "\n")
    (lean / "lakefile.toml").write_text('name = "Demo"\n\n[[lean_lib]]\nname = "Demo"\n')
    (lean / "Demo" / "Root.lean").write_text(
        "/-- 1 + 3 + ... + (2n-1) -/\n"
        "def Demo.oddSum : Nat → Nat\n  | 0 => 0\n  | n + 1 => Demo.oddSum n + (2 * n + 1)\n\n"
        "/-- The sum of the first n odd numbers is n². -/\n"
        "theorem Demo.oddSum_eq_sq : ∀ n : Nat, Demo.oddSum n = n * n := by\n  sorry\n")
    (lean / "Demo.lean").write_text("import Demo.Root\n")
    sh(["lake", "build"], lean)

    pg("init", "--lean-root", str(lean), "--module-prefix", "Demo.PG", "--root-decl", "Demo.oddSum_eq_sq",
       "--root-module", "Demo.Root", "--imports", "Demo.Root", "--budget", "8", "--open-problem", "no",
       "--informal", "1 + 3 + ... + (2n-1) = n² for every natural number n")
    pg("audit")

    # published results that could be used, from a small list
    shutil.copy(HERE / "known_results.md", work)
    pg("import", "--list", "known_results.md", "--origin", "literature", "--levels", "textbook=cited")

    # Route A: induction (base case + step)
    pg("add-node", "--id", "N1", "--stmt", "Demo.oddSum 0 = 0 * 0", "--tags", "Route A · induction",
       "--informal", "Base case: the empty sum is 0", "--s-true", "0.95", "--s-prove", "0.95",
       "--reason", "true by computation")
    pg("add-node", "--id", "N2", "--stmt", "∀ n : Nat, Demo.oddSum n = n * n → Demo.oddSum (n + 1) = (n + 1) * (n + 1)",
       "--tags", "Route A · induction", "--testable",
       "--informal", "Step: adding 2n+1 to n² gives (n+1)²", "--s-true", "0.95", "--s-prove", "0.7",
       "--reason", "an identity between polynomials; only the arithmetic automation is uncertain")
    pg("add-edge", "--id", "E0", "--head", "N0", "--tails", "N1,N2", "--strategy", "induction",
       "--informal", "Nat.rec on n with base N1 and step N2")

    # Route B: double the sum, then cancel the factor 2
    pg("add-node", "--id", "N3", "--stmt", "∀ n : Nat, 2 * Demo.oddSum n = 2 * (n * n)",
       "--tags", "Route B · doubling", "--informal", "Twice the sum is 2n² (pair the terms Gauss-style)",
       "--s-true", "0.95", "--s-prove", "0.3",
       "--reason", "classical, but the pairing needs reindexing lemmas for sums")
    pg("add-node", "--id", "N5", "--stmt", "∀ a b : Nat, 2 * a = 2 * b → a = b",
       "--tags", "Route B · doubling", "--informal", "Cancel the factor 2", "--s-true", "0.95", "--s-prove", "0.95",
       "--reason", "linear arithmetic")
    pg("add-edge", "--id", "E1", "--head", "N0", "--tails", "N3,N5", "--strategy", "double and cancel",
       "--informal", "apply N5 to N3 n")

    # Route C: a tempting off-by-one recurrence
    pg("add-node", "--id", "N4", "--stmt", "∀ n : Nat, Demo.oddSum (n + 1) = Demo.oddSum n + 2 * n",
       "--tags", "Route C · recurrence", "--testable",
       "--informal", "Each new odd number is 2n (off by one)", "--s-true", "0.7", "--s-prove", "0.7",
       "--reason", "looks like the definition, but the index is not checked")
    pg("add-edge", "--id", "E2", "--head", "N2", "--tails", "N4", "--strategy", "rewrite",
       "--informal", "rewrite the step with the recurrence")

    # cheap actions first
    pg("log", "N2", "--action", "SEARCH", "--outcome", "not_found", "--cost", "0.1",
       "--approach", "searched the core library for a sum-of-odds lemma")
    pg("log", "N2", "--action", "TEST", "--outcome", "test_pass", "--cost", "0.1",
       "--approach", "#eval for n ≤ 50")
    pg("log", "N4", "--action", "TEST", "--outcome", "test_fail", "--cost", "0.1",
       "--approach", "#eval for n ≤ 5", "--stuck-goal", "n = 0: oddSum 1 = 1, but oddSum 0 + 2 * 0 = 0",
       "--lesson", "the n-th odd number is 2n+1, not 2n")
    # the refutation is checked by Lean before the node is marked
    (lean / "Demo" / "PG" / "N4_false.lean").write_text(
        "import Demo.Root\n\ntheorem Demo.PG.N4_false :\n"
        "    ¬ (∀ n : Nat, Demo.oddSum (n + 1) = Demo.oddSum n + 2 * n) :=\n"
        "  fun h => absurd (h 0) (by decide)\n")
    sh(["lake", "build", "Demo.PG.N4_false"], lean)
    pg("set", "N4", "--status", "refuted")
    pg("log", "N2", "--action", "ATTEMPT", "--outcome", "lean_error", "--cost", "1",
       "--approach", "intro n h; omega", "--differs-from", "first attempt",
       "--stuck-goal", "omega could not prove the goal: (n + 1) * (n + 1) is nonlinear",
       "--lesson", "unfold oddSum and expand (n+1)*(n+1) with Nat.add_mul / Nat.mul_add before omega")
    pg("log", "N3", "--action", "ATTEMPT", "--outcome", "budget_out", "--cost", "1",
       "--approach", "pair term k with term n-1-k", "--differs-from", "first attempt",
       "--stuck-goal", "the pairing needs a reversed-sum lemma that is itself an induction",
       "--lesson", "no cheaper than route A; park it")
    pg("board", "--out", str(HERE / "BOARD_midway.html"))

    # genuine proofs for route A
    pg_dir = lean / "Demo" / "PG"
    (pg_dir / "N1.lean").write_text(
        "import Demo.Root\n\ntheorem Demo.PG.N1 :\n    Demo.oddSum 0 = 0 * 0 := rfl\n")
    (pg_dir / "N2.lean").write_text(
        "import Demo.Root\n\ntheorem Demo.PG.N2 :\n"
        "    ∀ n : Nat, Demo.oddSum n = n * n → Demo.oddSum (n + 1) = (n + 1) * (n + 1) := by\n"
        "  intro n h\n  simp only [Demo.oddSum, h, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]\n  omega\n")
    (pg_dir / "E0.lean").write_text(
        "import Demo.PG.N1\nimport Demo.PG.N2\nimport Demo.Root\n\n"
        "theorem Demo.PG.E0 (h0 : type_of% @Demo.PG.N1) (h1 : type_of% @Demo.PG.N2) :\n"
        "    type_of% @Demo.oddSum_eq_sq := by\n"
        "  intro n\n  induction n with\n  | zero => exact h0\n  | succ k ih => exact h1 k ih\n")
    pg("log", "N2", "--action", "ATTEMPT", "--outcome", "proved", "--cost", "1",
       "--approach", "unfold, expand the product, then omega",
       "--differs-from", "expands (n+1)*(n+1) before calling omega, as the last lesson said")
    pg("log", "N1", "--action", "ATTEMPT", "--outcome", "proved", "--cost", "0.2", "--approach", "rfl")
    pg("log", "E0", "--action", "GLUE", "--outcome", "proved", "--cost", "0.3", "--approach", "induction on n")
    print(pg("audit"))
    pg("board", "--out", str(HERE / "BOARD.html"))
    print(f"wrote {HERE / 'BOARD_midway.html'} and {HERE / 'BOARD.html'}")
    if not a.work:
        shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    main()
