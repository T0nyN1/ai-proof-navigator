# Scoring and choosing the next step

This file answers: given the current theorem network and the model's confidences, where should the next attempt go? The data model is in `graph_model.md`.

Evidence labels: **[strong]** standard or proved results; **[weak]** a single preprint, a small sample, or our own simulation only; **[assumption]** a number we chose ourselves. The simulator and its raw output are not part of this repository; sections 8 and 9 summarize the setup and results.

## 0. Summary

- **Nodes carry scores, routes are what you decide between, key nodes are what you diagnose.**
  - A node stores beliefs: the probability that the statement is true, and the probability that one standard attempt proves it if it is true. The two are estimated and updated separately.
  - A route is a set of open nodes that together prove the root.
  - Key nodes (high Birnbaum importance, and hard) raise alerts and trigger a search for another route.
- **Biased confidences are handled in four ways:** shrinkage towards a base rate, a weak prior with Bayesian updates, independent review of key nodes, and keeping truth apart from provability.
- **The default rule is MC-gain.** For each possible action, estimate how much doing it once is expected to raise the probability of proving the root, divide by its cost, and take the largest. That gain equals (probability that one attempt succeeds) × (Birnbaum importance of the node). The importance is computed by Monte Carlo, so shared nodes are handled correctly. Thompson sampling (`--policy ts`) and "best route, fail first" (`--policy plan`) remain available. Cheap actions (SEARCH, TEST and the first GLUE on a new step) come first, without a score. Later GLUE attempts are scored like the rest.

## 1. Objective

Let r be the root and B the remaining budget. The ideal is a policy π that maximizes

  P( r is proved within budget B | π, current beliefs ).

This is a sequential decision problem under partial observation. Each attempt spends budget and also brings information, and EXPAND makes the graph itself grow. An exact solution is out of reach: on AND/OR graphs with shared nodes, even finding the cheapest order of tests with known probabilities is NP-hard [strong, Greiner, Hayward and Molloy, AAAI-02]. So the method takes the right structure from special cases with known solutions and combines them by sampling.

## 2. Node beliefs

### 2.1 Two quantities

For each open node v:

- **τ_v: the probability that the statement is true.** Intermediate lemmas proposed by a model are often false: too strong, missing a condition, off by one. This failure is entirely different from "cannot prove it". More attempts do not help; a counterexample search does.
- **q_v: the probability that one standard attempt proves it, if it is true.** Uncertainty about q_v is a Beta(α_v, β_v) distribution.

The next attempt succeeds with probability p_v = τ_v · E[q_v] = τ_v · α_v / (α_v + β_v).

The probability of a proof within H attempts is

  P_v(H) = τ_v · ( 1 − E[(1 − q_v)^H] ), where E[(1 − q)^H] = B(α, β + H) / B(α, β).

### 2.2 Updating after a failure

After a failed standard attempt (`stuck` or `budget_out`):

- Provability: β_v ← β_v + w. The weight is w = min(1, cost spent / expected cost of the item). So one standard attempt on a node with expected cost 1 counts fully, and one on a node with expected cost 5 counts 0.2. A `lean_error` counts a quarter, because it is mostly a formalization obstacle; it should lead to SEARCH or FORMALIZE.
- Truth: after k failures,

  τ_v(k) = τ_0 · R_k / ( τ_0 · R_k + 1 − τ_0 ), with R_k = B(α, β + k) / B(α, β).

  So repeated failure is itself evidence that the statement may be false. Example: with τ_0 = 0.9 and prior Beta(1, 1), three failures give R_3 = 1/4, and τ falls to 0.225 / 0.325 ≈ 0.69. The value of a TEST rises noticeably.

A passed small-case test raises the odds of truth by 1 / (1 − 0.5) = 2, assuming such a test catches a false statement half of the time [assumption]. `test_fail` and `suspect_false` push τ_0 down to at most 0.05. A node marked `refuted` drops out of the calculation, together with every edge that uses it.

**Repeating an idea is not new evidence.** An attempt whose `differs_from` cannot name a difference should not be run. This avoids waste, and also keeps the same blind spot from being counted several times and pushing the belief too low.

### 2.3 Where the confidences come from, and how bias is handled

When a node is created, **before any attempt**, the model states two numbers: s_true and s_prove. Both come from fixed bins (0.05, 0.15, 0.3, 0.5, 0.7, 0.85, 0.95) rather than a continuous scale. Stated confidences of language models tend to cluster at a few high values, and bins are steadier; [LEVER](https://arxiv.org/abs/2610.11862) does the same [weak].

There is evidence that models overstate their own success rates, while their ranking is better than chance [weak]. So the numbers serve as a prior, not as probabilities:

1. **Shrinkage.** p_0 = w · s + (1 − w) · b, with w = 0.5. The base rate b is 0.3 for provability and 0.7 for truth [assumptions]. A fitted calibration map is not used since version 0.2; see section 9. Shrinkage also pulls a low number up: a stated s_prove of 0.05 becomes 0.175 per attempt, and several attempts multiply it. For ordinary lemmas that is intended; for open problems section 2.5 puts a cap on top.
2. **Weak prior.** α = n_0 · p_0 and β = n_0 · (1 − p_0) with n_0 = 2 [assumption]. The prior is worth only two virtual attempts, so a few real outcomes outweigh it.
3. **Independent review.** For key nodes, or before spending a lot on one, a subagent that has not seen the reasoning gets only the statement, is asked to find a gap or a counterexample, and states its own confidences (`pg elicit --critic`). The two are averaged on the logit scale. This costs quota, so it is only suggested for key nodes.
4. **Measure the signal before trusting it.** After about 30 outcomes, `pg calib` reports the AUC of the confidences. Below 0.6 they carry almost no ranking information [assumed threshold].

### 2.4 Unit of cost

A **standard attempt** is one focused proof attempt with a fixed limit, by default about 40 tool calls or 20 minutes [assumption]. Expected costs c_v are given in this unit. Cheap actions (SEARCH, TEST, GLUE) usually cost much less than 1.

### 2.5 Open problems and cited results

**Items as hard as an open root are capped.** If the root is an open problem, a statement that is enough for it on its own is at least as hard. Stated confidences do not show this, and shrinkage hides it: a few leaves that only restate a conjecture, each with s_prove = 0.05, can give P(root) well above 0.5. So P(prove within the horizon) is capped at `hard_cap` = 0.01 [assumption] for

- the root itself, when it is marked `--open-problem yes`;
- leaves declared `--vs-root equivalent` or `stronger`;
- the last missing premise of a step whose glue Lean has verified, because that premise provably implies the root. This needs no declaration. If all premises are there and only the glue is a sketch, the glue is capped;
- any statement marked `--open-problem yes` itself, whatever the root is.

**They are one chance, not several.** Statements equivalent to the root are proved or not proved together with it, and a stronger one settles it too. If each had its own independent chance, P(root) would grow with the number of restatements in the graph. So the simulation uses one random number per world for all items that would settle the root alone: the root, `equivalent`, `stronger`, and the automatically detected ones, with their EXPANDs. Together they contribute the largest of their probabilities, at most `hard_cap`. Leaves marked only `--open-problem yes` do not settle the root alone and stay independent.

**Changing the cap.** `pg cap --set X --reason "..."`; `pg cap --default` goes back. The reason is stored in the graph and shown by `pg next` and on the board. A cap that was edited without a reason raises the alert `CAP`.

The chance of an EXPAND on such a node has the same cap, and one attempt gets the cap divided by H. The stated confidences are kept, so lifting the mark restores the score.

If the root has no mark, declaring one leaf equivalent or stronger is read as "the root is open". For a known theorem an equivalent form can be much easier, and that is often the whole proof; mark such a root `--open-problem no` and nothing is capped because of it.

A route with several weaker premises is not capped, since none of them is enough alone. If P(root) still exceeds 0.2 [assumption] for an open root, the alert `OPTIMISTIC` asks you to go through the reasons.

**Cited results count as given.** A `cited` node has probability 1 in the simulation and costs nothing in a plan. This is conditional on the source being right, and formalizing it is not free, so `pg next` lists the cited results the routes rest on. When only they are missing, it reports `CONDITIONAL` and recommends FORMALIZE. An `external` node keeps its confidence and is scored like an open one.

## 3. Probabilities on the graph: Monte Carlo for shared nodes

Treating the graph as a tree gives wrong answers. Suppose the root has two routes. Route 1 needs A and B1, route 2 needs A and B2, P(A) = 0.5, and B1 and B2 are almost certain. The tree formula gives 1 − (1 − 0.5)² = 0.75. In fact both routes hinge on the same A, and the right answer is 0.5. Shared lemmas are common in proofs, so `pg` uses Monte Carlo:

1. Draw M = 4096 "worlds". In each world, every open node is provable with probability P_v(H), and every sketched glue step holds with its own probability.
2. In each world, compute by least fixpoint whether the root can be proved. Proved nodes and verified glue count as given.
3. This yields:
   - **P(root):** the share of worlds in which the root is provable;
   - **Birnbaum importance I_v = P(root | v provable) − P(root | v not provable):** computed in the same worlds with v forced to 1 and to 0;
   - **key nodes:** high I_v and low P_v, the bottlenecks that everything has to pass through.

The worlds are stored as bits of integers, so one pass over the graph handles all of them at once.

## 4. The selection rule

### 4.1 Special cases with a known optimum

From Greiner, Hayward and Molloy (AAAI-02) and Simon and Kadane (1975). Every open leaf v has success probability p_v and cost c_v, leaves are independent, each is tested once, and the goal is to settle the root at the least expected cost.

- **Pure OR** (alternative routes with one leaf each): try them in decreasing order of p_v / c_v.
- **Pure AND** (leaves that must all be proved): try them in decreasing order of (1 − p_v) / c_v. Test first what is most likely to fail and cheap; one failure ends the route and saves the rest of its cost.
- **Two levels** (OR over routes, AND inside a route, no sharing): with P_R = ∏ p_v and the expected cost in fail-first order

  E[C_R] = c_1 + p_1 c_2 + p_1 p_2 c_3 + …,

  handle the routes in decreasing order of P_R / E[C_R], fail first inside each route. This is optimal for trees of depth at most 2 [strong].
- **General AND/OR graphs with shared nodes:** NP-hard, no simple optimal rule [strong].

**These results assume more than we have here.** They take p as known and each test as done once. Here p is uncertain, attempts can be repeated, the goal is a proof within a budget, and lemmas are shared. So the rules are used only as local structure, without any claim of optimality.

### 4.2 The default: MC-gain

In each round:

1. **Cheap actions first.** New nodes get a SEARCH. New statements with computable content get a TEST. New edges get a GLUE attempt.
2. **Score.** For every open node and every sketched edge v, compute p_v · I_v / c_v. This is the expected gain in P(root) from one attempt, per unit cost.
3. **Act** on the item with the largest score: ATTEMPT for a node, FORMALIZE for an informal node, GLUE for a sketched edge, EXPAND for a virtual edge (section 4.3).
4. Record, update, and redraw the map.

**The horizon H matters.** I_v and P_v(H) depend on how many attempts a node can still get. Without a budget H = 3 [assumption]. With a budget H depends on what is left; see section 9.

**Alternatives kept as options.** `--policy plan` follows the best route by P_R / E[C_R], fail first. `--policy ts` does the same after drawing the beliefs from their posteriors (Thompson sampling). With `ts`, `--batch N` draws independently for each pick, which suits parallel subagents.

### 4.3 When to look for another route: virtual edges

EXPAND has to compete with ATTEMPT for the budget. So every open node v gets a **virtual edge** that stands for "a decomposition nobody has proposed yet":

- its prior success probability is p_exp · δ^n, where n counts the EXPANDs already done on v; p_exp = 0.2 and δ = 0.7 [assumptions], so new ideas get harder to find;
- its cost is one EXPAND plus the expected follow-up work, 2 standard attempts by default [assumption].

If the virtual edge scores best, the action is EXPAND(v). Two alerts also ask for it: `BOTTLENECK` (importance above 0.8 and probability within H = 3 attempts below 0.2 [assumptions], whatever the budget) and `STALE` (three failures since the last new idea).

### 4.4 Stopping

- The root is derivable: `pg audit` writes `Final.lean` and audits it. Only after that is the theorem reported as proved.
- P(root) stays below about 0.05 for several rounds, and the priors of all virtual edges have decayed: stop and report the best routes and where each is stuck.
- The budget is used up: a `BUDGET` alert asks to report to the user.

## 5. Actions

| Action | On | What it does | Cost | What it changes |
|---|---|---|---|---|
| SEARCH | node | look in Mathlib and the project for an existing result | low | may become `library` or `proved` |
| TEST | node | look for a counterexample in small cases | low | τ |
| FORMALIZE | node | write the statement in Lean (a `sorry` stub) | low to medium | `informal` → `open` |
| GLUE | edge | prove "premises ⇒ conclusion" | low to medium | `glue_status` |
| ATTEMPT | node | one standard proof attempt | 1 | `proved`, or a new edge from a partial proof, or updated beliefs |
| EXPAND | node | propose a new decomposition | medium | the structure of the graph |

## 6. Considered, but not the default

- **Greedy on raw confidence:** the simplest rule, but fully exposed to bias; an overrated node keeps absorbing the budget. It is the baseline in the simulations.
- **UCB-style bounds:** need a tuned exploration constant, and fit the two-level "true × provable" structure less naturally.
- **MCTS or PUCT** (as in HyperTree Proof Search or AlphaProof): need thousands of cheap expansions and a value network. Here one action is a long attempt by an agent.
- **Proof-number search:** uses no probabilities and counts the leaves still to be proved. It suits many cheap leaves.

## 7. What the simulations asked

They call no model and run on synthetic AND/OR graphs. The questions were: with biased confidences, how much does a structured rule gain over "attack what looks most certain"? How should shared nodes be handled? Is random exploration worth it? The pass criteria were written down before the results were seen.

## 8. Simulation results behind the default (December 2026)

**Setup.** Four families of graphs: F1, two levels without sharing; F2, random AND/OR graphs of three to four levels with about 20% shared nodes; F3, a bottleneck shared by most routes; F4, about 30% false lemmas. 400 random instances per family, and all policies ran on the same instances. The simulator contains things the algorithm does not assume: correlated failures within groups of lemmas, and noisy cost estimates. EXPAND was turned off and all glue was verified in advance.

Share of instances in which the root was proved within budget, averaged over the four families (confidences biased upwards by b = 0.5, noise σ = 1.0, budget 30):

| Policy | Average | Against greedy on raw confidence (percentage points) |
|---|---|---|
| greedy_raw (attack what the model is most certain of) | 0.152 | 0 |
| random | 0.192 | +4 |
| greedy_bayes (greedy, with shrinkage and Bayesian updates) | 0.268 | +12 |
| ts_ao (Thompson sampling) | 0.347 | +20 |
| ts_ao_test (the same, with TEST) | 0.354 | +20 |
| lever_like (our imitation of LEVER: minimize estimated cost, double the estimate after a failure) | 0.362 | +21 |
| sk_static (best route, fail first, posterior means) | 0.403 | +25 |
| **mc_myopic (MC-gain)** | **0.425** | **+27** |

The ranking stayed essentially the same in four other settings of bias and noise (b = 0 and 1.0, σ = 0.5 and 2.0) and with budgets of 15 and 80.

**Conclusions [weak: our own simulation]:**

1. **Using the structure is worth a lot.** The policies that use routes gained about 20 to 27 points over "attack what looks most certain". Bayesian updating without structure got about half of that.
2. **Thompson sampling did not help here.** It was 5 to 8 points below the deterministic policies that use posterior means, also with a budget of 80. Our guess is that exploration does not pay for itself before the budget runs out.
3. **Minimizing cost did worse than maximizing the chance of a proof.** lever_like was about 6 points below MC-gain on average, about 4 points in F4, and close to it with a short budget of 15. One reason is that a single "cost" number cannot tell "hard" from "false". Note that lever_like is our approximation from the paper's description, not LEVER itself.
4. **TEST made no clear difference in this setup**, where only half of the nodes could be tested and a test caught a false statement half of the time. It stays as a cheap action, because a model's real lemmas may be false more often.

**Limits.** The graphs are static, the model that generates the confidences is ours, and only the choice of the next step is compared. The real effect has to be seen on real Lean targets.

## 9. Changes in version 0.2

**The horizon follows the remaining budget.** With a budget (`pg budget --set N`), node v gets the horizon

  H_v = clamp( ⌊(remaining budget − cost of the other items in the cheapest plan containing v) / c_v⌋ + 1, 1, 10 ),

and P_v(H_v) replaces P_v(3) in the Monte Carlo step. The score p·I/c is unchanged. The remaining budget is the budget minus the cost of the logged actions, or the value given with `pg next --remaining`. Without a budget nothing changes from 0.1.

- Against "0.1 with TEST first", on fresh random seeds, this gained 0.63 points (95% interval +0.25 to +1.02), and was positive in all 7 settings [weak, simulation].
- **This comparison was not the pre-registered one.** The registered criterion was written for a variant in which EXPAND keeps the fixed horizon. That variant scored −0.02 and did not pass. The switch for it (`bh_expand_fixed`) is off by default.

**Calibration fitting is off.** Version 0.1 fitted a Platt map from s_prove to the success of each attempt. Failures on false lemmas and repeated failures on hard ones both went into "provability", which was then multiplied by τ again. In simulation this lowered the success rate by about 4.2 points. Version 0.2 only diagnoses, and ignores stored maps. It records two kinds of data:

- attempts, with the number of earlier failures;
- direct evidence of truth: proved by Lean, `pg set --status refuted`, or a counterexample from a TEST.

Without the second kind, "false" and "hard" can hardly be told apart in the data.

**Tried and not adopted:** fail-first inside routes, shared difficulty between similar lemmas, rollouts, and a block index for routes. With biased confidences none of them gave a measurable improvement (`algorithm_exploration.md`). The largest remaining potential is in gathering information: counterexamples, refutations, independent review.

## 10. Changes in version 0.3

- Cap for items as hard as an open root, cited results as given, and a required reason for each confidence (section 2.5).
- The selection rule is unchanged. Graphs without the new marks and without `library` nodes that lack a Lean name are scored exactly as in 0.2.
- These changes come from use on a real open problem, not from a simulation. The cap of 0.01 and the alert threshold of 0.2 are assumptions; what matters is that such leaves no longer look promising.

## 11. Changes in version 0.3.1

- All items that would settle an open root alone share one chance (section 2.5). Before, P(root) was roughly the cap times their number.
- `pg cap` changes the cap and requires a reason.
- Graphs whose root is not capped are scored as in 0.3.
