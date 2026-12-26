# AI Proof Navigator

**A route map and navigator for AI-assisted Lean 4 proofs, as a Claude Code skill.**

Proving a hard theorem is mostly trial and error: you try a route, it fails, you split a lemma, you find out one of your lemmas was false. `ai-proof-navigator` keeps all of that in one persistent graph and uses it to decide what to try next. The Lean kernel stays the only judge of what is proved.

[中文说明](README.zh-CN.md)

![Board of the demo project, midway through the proof](docs/images/01_midway_overview.jpg)

## What it does

- **Keeps a route graph.** The target, its lemmas and the proof steps between them form an AND/OR hypergraph. Several premises together imply a conclusion; several alternative steps for the same conclusion are alternative routes. Lemmas can be shared between routes. The graph lives in `proofgraph/` next to your Lean project and survives across sessions.
- **Remembers failures.** Each attempt is logged with its outcome (`stuck`, `lean_error`, `budget_out`, `partial`, `refuted`, ...), the goal it got stuck on and the lesson learned. Before a new attempt the skill must state how it differs from the earlier ones. Partial proofs turn their remaining goals into new nodes.
- **Lets Lean decide.** `pg audit` builds the project and decides from Lean which lemmas and steps count as proved. It rejects `sorry`, non-standard axioms (including `native_decide`), changed statements (type fingerprints) and glue theorems whose type is not "premises → conclusion". When the target becomes derivable, it assembles a `Final.lean` and audits that too. The self test checks seven kinds of cheating.
- **Chooses the next step.** Each lemma carries two numbers: the probability that it is true, and a Beta belief about whether one attempt proves it if it is true. The model's stated confidence is only the prior; logged outcomes update it. Repeated failures lower the truth estimate and push towards a counterexample search. `pg next` picks the action with the largest expected gain in P(target proved) per unit cost. It runs a Monte Carlo estimate over the graph, so shared lemmas are counted correctly, and it can stay within a budget you set. Cheap actions (library search, small-case tests, glue) come first.
- **Puts known results next to your own.** The graph shows the problem, the published results you can use, and the local work, each marked by origin. `pg import --list` reads a Markdown or JSON library of results, and `pg next` warns when the graph falls behind it. Published theorems count as given in the score, but never as proved.
- **Does not flatter open problems.** If the target is unsolved, any lemma that is enough for it on its own is capped near 0, however confident the model is. Restating the target many times does not raise the estimate either.
- **Shows it all on a board.** `pg board` writes `proofgraph/BOARD.html`, a single offline page:
  - an outline and a layered graph with collapsible groups;
  - route highlighting;
  - a detail panel for every lemma, its routes and its attempts;
  - an attempts log, candidate routes and search;
  - a Settings button (bottom left) for light or dark appearance, English or Chinese interface, animation and the minimap.

  It needs no server and loads nothing from the network.

The skill is the **strategy layer**. For the tactics inside a single file it works with [lean4-skills](https://github.com/cameronfreer/lean4-skills) (the `lean4` plugin) and [lean-lsp-mcp](https://github.com/oOo0oOo/lean-lsp-mcp) when they are installed. Without them it compiles files with plain `lake`.

## Install

You need [Claude Code](https://claude.com/claude-code), Python 3.9+ and Lean 4 through [elan](https://github.com/leanprover/elan). No Python packages are needed.

```bash
git clone https://github.com/T0nyN1/ai-proof-navigator.git
```

```bash
cd ai-proof-navigator && ./install.sh
```

`install.sh` links the folder to `~/.claude/skills/ai-proof-navigator` and runs the self test. The test builds a throwaway core-Lean project, takes about 30 seconds and uses no network. `./install.sh --lsp` also registers lean-lsp-mcp (needs `uv`). The `lean4` plugin is optional; install it from inside Claude Code:

```text
/plugin marketplace add cameronfreer/lean4-skills
/plugin install lean4
```

## Use

In a Lean project, ask Claude Code something like *"use ai-proof-navigator to prove `MyProject.main_theorem`"*. The skill then:

1. asks where it may write files, freezes the target statement, and imports theorems you already have (`pg init`, `pg audit`, `pg import`);
2. loops: `pg next` → do the action (search, test, attempt, glue, expand) → `pg log` → `pg audit`;
3. stops when `pg audit` reports `FINAL OK`, when the budget runs out, or when every route looks hopeless, and reports the best routes and where each one is stuck.

You can also call the command-line tool yourself (`python3 scripts/pg.py --help`):

| Command | What it does |
|---|---|
| `pg init` | create `proofgraph/` with a frozen root theorem |
| `pg add-node`, `pg add-edge` | add a lemma (writes a `sorry` stub) or a proof step (writes a glue stub) |
| `pg log` | record an action and its outcome; updates the beliefs |
| `pg audit` | build, check sorry, axioms and fingerprints, verify glue, assemble `Final.lean` |
| `pg next` | recommend the next action(s) |
| `pg failures <id>` | show earlier failures on a node and its relatives |
| `pg status`, `pg score`, `pg render` | table, P(root) and importance, `ROUTEMAP.md` |
| `pg import --list`, `pg sync` | bring in a library of results; catch up when it has changed |
| `pg cap` | show or change the cap for open problems; a change needs a reason |
| `pg board` | write the interactive `BOARD.html` |
| `pg budget`, `pg calib` | set a budget; calibration diagnostics |

## Demo

`examples/odd-sum/` is a small scripted session with real Lean audits, on a core-Lean target: 1 + 3 + … + (2n−1) = n²:

- an induction route, proved and audited;
- a doubling route, left open after a failed attempt;
- an off-by-one recurrence, caught by a small-case test and refuted in Lean.

Open `examples/odd-sum/BOARD_midway.html` and `BOARD.html` in a browser, or rebuild them with `python3 examples/odd-sum/build_demo.py`. The attempts are scripted to show the workflow; every *proved* status comes from `pg audit`.

| Selecting a lemma highlights its routes | After the audit: the root is derivable |
|---|---|
| ![](docs/images/02_select_node_route.jpg) | ![](docs/images/03_proved_overview.jpg) |

![The settings panel, with the dark appearance](docs/images/04_settings_dark.jpg)

## How well does it work?

The evidence so far is **simulation only**: synthetic proof graphs with correlated failures, false lemmas and cost noise (`references/scoring.md` §8–9, `references/algorithm_exploration.md`).

- Policies that use the route structure proved about 20 to 27 percentage points more targets than "attack the lemma the model is most confident about" (35–43% against 15%, averaged over four graph families).
- The default policy (expected gain in P(root) per unit cost) was the best of the policies tried. It came out ahead of Thompson sampling, best-route fail-first, and a LEVER-style cost-minimizing policy. The LEVER-style policy is our own approximation, not LEVER itself.
- An oracle that knows the true difficulties does about 21 points better still. The remaining headroom seems to be in *getting information* (tests, refutations, independent review), not in the selection formula.

There is no head-to-head comparison on real Lean targets yet. Treat the numbers as design evidence, not benchmark results.

## Related work and what is different

Keeping a lemma DAG or AND/OR graph with failure memory is now common, for example:

- [HyperTree Proof Search](https://arxiv.org/abs/2205.11491)
- [Aristotle](https://arxiv.org/abs/2510.01346)
- [Goedel-Architect](https://arxiv.org/abs/2606.06468)
- [LEVER](https://arxiv.org/abs/2610.11862)
- CoCo-Prover and Maestro

So is telling false lemmas apart from hard ones *qualitatively*: Goedel-Architect's `STATEMENT_WRONG` vs `PROOF_TOO_HARD`, Aristotle's negation branch, and lean4-skills' disprove step.

Our design choices are:

1. **Two numbers per lemma.** Each lemma has a probability of being true and a Beta belief about per-attempt success if true. Repeated failures lower the truth estimate by Bayes' rule.
2. **Next action by gain per cost.** The next action maximizes the Monte Carlo gain in P(root proved within budget) per unit cost. This handles shared lemmas, because it is Birnbaum importance from reliability theory. A "new decomposition" option takes part in the same comparison, in the spirit of [AB-MCTS](https://arxiv.org/abs/2503.04412)'s GEN node.
3. **Confidence only as a prior.** The model's stated confidence is only a prior. Outcomes and direct truth evidence are logged for calibration diagnostics. Fitting a calibration map has been disabled since 0.2, because a Platt fit hurt in simulation.
4. **"Proved" only from Lean.** Whether something is proved is read from Lean at every audit: sorry, axioms and statement fingerprints.

Each ingredient has precedents: search theory, reliability theory, Simon–Kadane ordering, and LEVER's binned estimates. As of December 2026 we have not seen them combined in an LLM proof agent. This is a tool, not a claim of a new algorithm.

## Status and limits

- Version 0.3.1. It is tested end to end on core Lean (self test, 27 checks). Graphs from 0.2 still load; `pg migrate` adds the new fields. The importer has been run read-only on a Mathlib project. A full `pg audit` on a large Mathlib project has not been exercised much yet.
- `refuted` is set by hand. The skill tells Claude to prove the negation in Lean first, but `pg set` does not check that.
- Results from the literature (`cited`, or `external` for claims you do not rely on yet) never count as proved. A route that needs one does not complete the target; for a conditional theorem you state the assumption yourself.
- Whether a lemma is as hard as an open target is mostly your or the model's judgement. Only lemmas that Lean shows to be sufficient on their own are detected automatically.
- Everything is in English by default. The board and `ROUTEMAP.md` also come in Chinese: use the board's Settings button, or `pg init --lang zh` for a whole project. Your own statements and notes are never translated. `references/algorithm_exploration.md` is a condensed translation of a longer Chinese note.
- `pg audit` runs `lake build` and writes stub files under the module prefix you choose. The skill asks before touching an existing project.

## License

MIT, see [LICENSE](LICENSE). lean4-skills and lean-lsp-mcp are separate projects under their own licenses; this repository does not include their code.
