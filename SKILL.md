---
name: ai-proof-navigator
description: Long-horizon Lean 4 theorem proving with a persistent proof route graph — an AND/OR hypergraph of the target, lemmas, proof steps and failed attempts, kept in proofgraph/ across sessions. Every result is audited by the Lean kernel (no sorry, standard axioms only, statement fingerprints, assembled Final theorem). The next action is chosen by expected gain in P(prove the root) per unit cost, from stated confidences updated by outcomes. Use when the user wants to prove a theorem or attack a conjecture in Lean over many steps or sessions, asks which lemma or route to try next, wants a proof roadmap, lemma decomposition, failure log or proof board (证明导航 / 证明路线图 / 定理网络 / 引理分解 / 失败记录 / 看板), wants to see or visualize the theorem network, or a proofgraph/ directory exists. Works with the lean4 plugin (cameronfreer/lean4-skills) and lean-lsp-mcp when installed.
---

# AI Proof Navigator v0.3

This skill is the **strategy layer**: it decides what to prove, in what order, and which routes are dead. The **tactic layer** (filling the `sorry`s in one file) belongs to the lean4 plugin's workflows and lean-lsp-mcp. When they are not installed, use the built-in procedure in section 5.

Command line: `pg` stands for `python3 ~/.claude/skills/ai-proof-navigator/scripts/pg.py` (if the skill is installed elsewhere, use `scripts/pg.py` in the skill's folder). All state lives in the project's `proofgraph/`. After an interruption, resume from `pg status` and `proofgraph/ROUTEMAP.md`.

Language: talk to the user in their own language. `ROUTEMAP.md` and `BOARD.html` are in English by default. For a Chinese-speaking user, pass `--lang zh` to `pg init` (stored for the project), or to `pg render` and `pg board`.

## 1. Hard rules

1. **Only `pg audit` can declare something proved.** It checks that:
   - the file compiles and nothing depends on `sorryAx`;
   - the axioms are only `propext`, `Quot.sound` and `Classical.choice`;
   - the type fingerprint has not changed;
   - the file contains no `skipKernelTC`, `implemented_by`, `@[extern]` or `unsafe`;
   - the type of each glue theorem really is "premises → conclusion".

   When the root becomes derivable, it writes `Final.lean` and audits that too. Anything that has not passed the audit is, to the user, only a "candidate proof, audit pending".
2. **The root statement is frozen.** Do not change the root's Lean statement. If you think it is wrong, open another node and tell the user. `pg audit` catches a changed fingerprint.
3. **Cheap before expensive.** Do the cheap actions listed by `pg next` (SEARCH, TEST, GLUE) first. Search the library for every new lemma. If it has computable content, look for small counterexamples.
4. **Do not repeat a failure.** Before an ATTEMPT, run `pg failures <id>` and state in `--differs-from` how this one differs from the earlier ones. If you cannot name a difference, skip the ATTEMPT and do an EXPAND or a TEST.
5. **Pass on diagnostics, not failed proofs.** Whoever makes the attempt (you or a subagent) gets only the statement, the proved lemmas available, the goals earlier attempts got stuck on, the error messages and the lessons. Do not hand over the text of a failed proof: there is evidence that it makes the next attempt worse.
6. **State confidence before the attempt, using the bins** 0.05, 0.15, 0.3, 0.5, 0.7, 0.85, 0.95. Give two numbers: `--s-true` (the statement is true) and `--s-prove` (one standard attempt proves it, if it is true). Do not revise them afterwards; `pg log` does the updating.
   - **Give the reason too** (`--reason`; `pg elicit` refuses without it): what makes the statement plausible, and what makes it provable in one attempt.
   - **If the target is an open problem, judge each leaf against it**: `--vs-root weaker|equivalent|stronger`, and `--open-problem yes` for a leaf that is a known unsolved problem itself. A leaf that is as hard as an open target is capped near 0, and all leaves that would settle the target alone count as one chance: adding another restatement does not raise the score. Restating an open problem does not make it easier.
7. **`pg log` every action**, including failures, cheap actions and EXPAND. Classify failures correctly:
   - `stuck`: stuck on the mathematics;
   - `lean_error`: a formalization obstacle, such as a missing API or a type class problem;
   - `budget_out`: the budget of a standard attempt is used up;
   - `partial`: subgoals remain; turn them into a new route as in section 4;
   - `refuted`: the statement is false.

## 2. Before you start

- `pg` needs `lake` (from elan) and Python 3.9+, nothing else.
- On a new machine, run the self test once (no network, about half a minute): `python3 ~/.claude/skills/ai-proof-navigator/tests/selftest.py`. All 27 checks should say PASS.
- Recommended but not required: the lean4 plugin (`/lean4:autoprove` and others) and lean-lsp-mcp (`lean_goal`, `lean_multi_attempt`, `lean_loogle` and others). Look for skills starting with `lean4:` or MCP tools starting with `lean_` in the current session. If there are none, use section 5's built-in procedure. Do not install them yourself; tell the user about `install.sh` in the skill's folder.

## 3. First use: building the graph

The full procedure is in `references/seeding.md`. In short:

1. **Find or create a Lake project.** Prefer the user's existing Lake project, so that its Mathlib is reused. Put the target theorem in a Lean file (`:= by sorry`) that compiles. **`pg add-node`, `add-edge` and `audit` write files into the Lake project, in the directory of `--module-prefix`** (such as `<Lib>/PG/N3.lean` and `Final.lean`), and `pg audit` runs `lake build`. Tell the user where files will be written and get their agreement first. If they do not want their project touched, create a separate Lake project.
2. **Create the graph.** Run `pg init --lean-root <Lake project> --module-prefix <Lib>.PG --root-decl <full name of the target> --root-module <its module> --informal "<statement in words>"`, then `pg audit` to register the root's fingerprint.
   - Add `--open-problem yes` if the target is unsolved, `no` if it is a known theorem. It decides whether leaves equivalent to the root are capped (`references/scoring.md`, section 2.5).
   - Agree with the user how much to spend and record it with `pg budget --set <standard attempts>` (or `--budget N` at init). With a budget, `pg next` estimates the chance of finishing each route within what is left.
   - Check separately that the root statement is faithful: definitions, index ranges, natural-number subtraction, quantifiers. Ideally an independent subagent does this, seeing only the original problem and the Lean statement.
3. **Bring in existing work.**
   - `pg import --modules A,B` (after `lake build A B`) imports the Lean theorems already in the project and classifies them as proved or open by their axioms.
   - Add lemmas from registries and notes with `pg add-node`; without a Lean statement they start as informal nodes, also when there is a proof on paper.
   - **Published results:** `pg add-node --kind cited --source "<paper, theorem number, link>"` for a theorem you accept as proved. The score takes it as given; the final theorem still needs it in Lean. Use `--kind external` for a claim you do not rely on yet, such as an unreviewed preprint.
   - **A list or library of results** (Markdown or JSON): `pg import --list <file or folder> --origin literature|local|mathlib --levels "A=cited,B=external,..."`; look at `--dry-run` first. The list is registered, and `pg next` raises `BEHIND` when it has entries the graph lacks. Then run `pg sync`. The format is in `references/seeding.md`, section 2.
   - The graph should show three things: the problem, the published results that can be used now, and the local work. It is a stock of usable results for choosing routes, not a history of the field.
   - Record routes known to fail with `pg log <id> --action ATTEMPT --outcome stuck --cost <spent> --lesson "<source and reason>"`. Their cost counts as spent, so set the budget afterwards and include it (`pg budget` shows what is spent). `--cost 0` avoids that, but then the failure does not change the beliefs.
4. **Research.** Look in Mathlib (`exact?`, Loogle, LeanSearch), the literature, formal-conjectures and Zulip.
5. **First decomposition.** Propose 2–4 routes to the root that share as little as possible.
   - For each new lemma: `pg add-node --stmt "<Lean type>" --informal ... --s-true .. --s-prove .. [--testable]`. This writes a `sorry` stub and type-checks it.
   - For each step: `pg add-edge --head <conclusion> --tails <premise1,premise2> --strategy <kind> --informal ...`. This writes the glue stub `theorem <E> (h0 : type_of% @premise1) ... : type_of% @conclusion`.
6. **Review.** Run `pg next` and `pg render`, show the user the main points of `proofgraph/ROUTEMAP.md`, and start the loop once they agree with the direction.

## 4. Main loop

```
pg audit            # reconcile with Lean (always after changing a .lean file)
pg next             # cheap actions, recommended action, best routes, key nodes, alerts
<do the action>
pg log <id> --action <A> --outcome <O> --cost <spent> --approach "..." --differs-from "..." --stuck-goal "..." --lesson "..."
pg render           # every few actions, or before the session ends
pg board            # write proofgraph/BOARD.html, the interactive board
```

By default `pg next` picks the action with the largest expected gain in P(root proved) per unit cost. With a budget, "can be proved" is judged by the number of attempts the remaining budget allows. When the budget is used up a BUDGET alert appears: stop and ask the user whether to add more. In simulation this rule beat Thompson sampling, best-route fail-first, a LEVER-style cost minimizer and "attack what looks most certain" (`references/scoring.md`, section 8). Follow it unless you have a specific reason not to, and give that reason in `pg log --approach`.

**Board.** `pg board` writes the whole graph to a single web page, `proofgraph/BOARD.html`. It needs no network and no server; open it with a double click or `open`. It has:

- a route graph folded by group, conclusions above and premises below, where ● means that all premises are needed;
- for each statement: its text, Lean name, probability estimates, the routes that prove it and all its attempts;
- where each statement comes from (the problem, published, local, Mathlib), as a card colour and a tag, with a filter;
- tabs for attempts and candidate routes, search, filters by status, and a Settings button (bottom left) for light or dark appearance, interface language, animation and the minimap.

Generate it when the user wants the overall picture, or when you report at the end of a session, and give them the path. `--no-score` skips the Monte Carlo step, which is faster on large graphs.

**Act on alerts:**

- `BOTTLENECK`: a key node is hard to prove. EXPAND around it to find a route that avoids it.
- `STALE`: too many failures on one node. No more ATTEMPT; do an EXPAND or a TEST.
- `SUSPECT-FALSE`: repeated failures have lowered the probability that it is true. Look for a counterexample first.
- `TAINTED`: a forbidden axiom or construct was used, or a glue theorem has the wrong type.
- `DRIFT`: the Lean statement of a node or glue theorem was changed.
- `BEHIND`: a registered list or an imported Lean module has moved on. Run `pg sync` before you choose a route.
- `NO-REASON`, `UNJUDGED`: a leaf on an active route has no reason for its confidence, or has not been compared with an open root. Fix this before trusting the score.
- `OPTIMISTIC`: P(root) is high although the root is an open problem. Some leaf is rated too high; go through the reasons.
- `CAP`: `hard_cap` was changed without a reason. Change it only with `pg cap --set X --reason "..."`; the board shows both.
- `CONDITIONAL`: the root follows once the cited results are accepted. It is **not proved**; what is left is to formalize them.
- `LIBRARY`: a node marked as a library theorem does not exist in Lean, or uses `sorry`.

**How to do each action:**

- **SEARCH**: `exact?`, `apply?`, `simp?`, `grind`, `omega`, `decide`, `aesop`; with lean-lsp-mcp also `lean_local_search`, `lean_loogle`, `lean_leansearch`, `lean_hammer_premise`. If you find it, write the proof into the node's file, or run `pg set <id> --decl <Mathlib name> --status library`. Then `pg log <id> --action SEARCH --outcome found|not_found --cost 0.1`.
- **TEST**: use `decide`, `#eval` or `plausible` on small parameters, or a Python program if needed.
  - Log it with `--cost` as well (default 1, a whole standard attempt; a quick test is about 0.1).
  - Counterexample found: `--outcome test_fail`. Then prove the negation in Lean, for example `theorem <id>_false : ¬ (<statement>) := by decide`. **`pg audit` only checks declarations in the graph**, so register it: `pg add-node --decl <full name> --module <module> --informal "not <id>" --s-true 0.95 --s-prove 0.95`. When the audit reports that node as proved, compare its statement with `¬ <statement of id>` yourself and run `pg set <id> --status refuted`; `pg set` does not check anything.
  - None found: `--outcome test_pass`.
  - The lean4 plugin's `/lean4:disprove` also works, but it is interactive.
- **GLUE**: prove the glue file, where the premises are already hypotheses `h0 h1 …`. Then run `pg audit`; the status becomes verified. Glue that cannot be proved often means that the decomposition has a gap: `pg log <E> --action GLUE --outcome glue_failed --cost <spent>`, and if necessary `pg set <E> --glue-status broken`.
- **ATTEMPT**: one **standard attempt** on a node's file, meaning focused work with an upper limit. The default limit is about 40 tool calls or 20 minutes (an assumption). A project may choose another limit but must keep it constant, because it is the unit of cost. See section 5. Afterwards always run `pg audit` and `pg log`, whether it worked or not.
- **FORMALIZE**: give an informal node a Lean statement, with `pg set <id> --decl ... --module ...` or by recreating it as a `--stmt` node. Then `pg log <id> --action FORMALIZE --outcome formalized --cost <spent>`.
- **EXPAND**: propose a new decomposition of a node.
  1. Read `pg failures <id>` and the key nodes.
  2. Find an idea that differs from the existing routes: generalize, specialize, restate equivalently, introduce an auxiliary object, argue by contradiction, strengthen the induction hypothesis.
  3. Add the premises of each new route with `pg add-node` and the steps with `pg add-edge`.
  4. State confidences for the new leaves.
  5. `pg log <id> --action EXPAND --outcome expanded --cost <spent>`.

**Turning a partial proof into a new route** (when an ATTEMPT leaves subgoals):

1. At each remaining `sorry`, use `extract_goal` to get a standalone statement, and `pg add-node --stmt "<that statement>"`.
2. Move the unfinished proof into the glue file of a new edge, with each `sorry` replaced by the matching hypothesis `hᵢ`.
3. Verify the glue with `pg audit`.
4. Log the original node with `--outcome partial`.

This way a failed attempt still leaves structure in the graph.

**Independent review of key nodes** (optional, costs quota). For a node that `pg next` ranks as most important and that would be expensive, start a subagent that has not seen your reasoning. Give it only the statement, ask it to find a gap in the lemma or a counterexample, and have it state s_true and s_prove from the bins. Then run `pg elicit <id> --s-true .. --s-prove .. --critic`.

## 5. How to do one standard attempt

**With the lean4 plugin**: call autoprove on the node's file, limited in scope and without commits, for example:

```
/lean4:autoprove <path to the node's file> --max-cycles=4 --max-stuck-cycles=2 --max-total-runtime=20m --commit=never
```

It keeps the declaration header (so the statement does not change), and searches and fills `sorry`s in its own loop. Afterwards run `pg audit` and `pg log` as usual. The goals and diagnostics in its "stuck" report are the material for `--stuck-goal` and `--lesson`.

**Without the plugin (built-in procedure)**: do it yourself or start a subagent, in this order:

1. Read the node's file, the summary from `pg failures <id>` (diagnostics only, not failed proofs) and the list of proved nodes (`pg status`).
2. Try cheap automation: `exact?`, `apply?`, `simp?`, `grind`, `omega`, `aesop`.
3. Write a proof skeleton: split off intermediate steps with `have`, each with `sorry` at first, and make sure the skeleton compiles.
4. Fill the `sorry`s one at a time. Compile after each change: with lean-lsp-mcp use `lean_diagnostic_messages` and `lean_goal`; otherwise run `lake env lean <file>` in the Lake project's root.
5. Stop at the limit. Turn the remaining `sorry`s into a new route as in section 4 (`partial`), or record the goal you are stuck on (`stuck`).
6. **Do not change the statement on the `theorem` line.** No `axiom`, no `native_decide`, no `sorry` passed off as finished.

Template for a subagent's task:

> In the Lean project `<lean_root>`, prove `<declaration>` in `<file>`. Do not change its statement. Do not use axiom, native_decide or sorry. Limit: about 40 tool calls. Proved lemmas you can use: <list>. Earlier attempts got stuck on: <goals and lessons, without the failed proofs>. Idea for this attempt: <how it differs>. At the end, report whether it compiles, which sorrys remain and their goals, where you got stuck, and the lesson in one sentence.

## 6. Stopping and reporting

- **Proved:** only when `pg audit` prints `FINAL OK` may you tell the user it is proved. Report:
  - the theorem's name and where `Final.lean` is;
  - the nodes and glue used;
  - the list of axioms;
  - `external_assumptions`, if it is not empty: name the literature results involved.
- **Conditional results:** a `cited` node counts as given in the score, but not in the proof: with it the best you can report is "follows from <cited results>, not yet formalized". An `external` node is scored like an open one, and `pg next` may suggest proving it yourself. As long as it is not proved, a route that rests on it never makes the root derivable, and `pg` does not assemble a conditional theorem for you. Tell the user which assumption is missing. If they want the conditional theorem, state it explicitly with the assumption as a hypothesis.
- **No hope left:** P(root) stays very low, both on the current graph and counting EXPAND, and the nodes have been expanded repeatedly. Stop. Tell the user the best routes in ROUTEMAP, where each one is stuck and what you suggest, and let them decide.
- **Out of quota or time:** run `pg render` and `pg board` first, leave a note in the project's log if it has one, and continue next time from `pg next`.
- **Calibration:** since 0.2 `pg` only diagnoses calibration and no longer fits or applies a map. The old Platt map mixed up "false" and "hard to prove", and did harm in simulation. For calibration to become usable, direct evidence of truth has to be recorded:
  - after Lean has refuted a lemma, always mark it with `pg set <id> --status refuted`;
  - log a counterexample from a small-case test with `pg log <id> --action TEST --outcome test_fail --cost 0.1`;
  - `pg audit` records proved lemmas by itself.

  After about 30 ATTEMPTs, run `pg calib` to see how well the confidences rank outcomes (AUC). If the AUC is below 0.6, tell the user that the confidences carry almost no signal and that the choice rests mainly on structure and the failure record.

## 7. References

- `references/seeding.md`: building the first graph, step by step.
- `references/graph_model.md`: the data model.
- `references/scoring.md`: scoring, bias handling, the selection rule and simulation results.
- `references/algorithm_exploration.md`: how close the rule is to optimal, and what was tried instead.
- `references/lean_protocol.md`: what counts as proved, the audit, assembly, faithfulness review.
- `pg <command> --help`: the options of each command.
