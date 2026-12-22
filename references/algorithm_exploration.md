# How good is the selection rule? Models, proofs and simulations

This is a condensed English version of a research note from December 2026. It asks whether the current rule, MC-gain (`mc` below, see `scoring.md`), is optimal, and whether something simpler gets to a proof as fast. First we solved small cases exactly; then we compared candidates in a simulator, with pass criteria written down before the main run. The simulation code and raw data are not part of this repository.

Labels: **[proved]** proof given here; **[numerical]** computed exactly on given instances; **[simulation]** only as good as our simulator.

## 0. Summary

1. **The choice of the next step is close to its ceiling.** On small graphs where the beliefs are exactly right, `mc` is on average 1–2 percentage points below the Bayes-optimal policy, and 4–6 on tight-budget "easy plus risky" routes. [numerical]
2. **The remaining potential is in the estimates, not in the choice.** Giving `mc` the true parameters of each lemma (an oracle) raises the success rate by 21 points. The best of the selection-side candidates gained 1.8. [simulation]
3. **No candidate met the pre-registered criterion** (at least +2.0 points on average), so `mc` stayed the default. The closest was "horizon from the remaining budget, plus TEST first": +1.82 (95% interval +1.35 to +2.30), positive in all 7 settings. About +1.05 of that came from the horizon.
4. **The Platt calibration planned in 0.1 made things worse** (−4.2 points, negative in all 7 settings). It is disabled in 0.2.
5. **A cheaper rule does about as well.** A block index for routes needs no Monte Carlo and takes 0.04 s per decision on a 200-node graph, against 0.6 s for `mc` at the time. Its success rate did not differ measurably (−0.25, interval −0.67 to +0.17).

## 1. Notation

For an open node v, τ_v is the probability that it is true, and q_v ~ Beta(a, b) the chance that one attempt proves it if it is true. After k failures the next attempt succeeds with probability

  h_v(k) = τ_v(k) · a / (a + b + k).

The number of attempts until a proof is a mixture of geometric distributions, plus a mass 1 − τ at "never". **Such a mixture has a decreasing failure rate (DFR): h_v(k+1) ≤ h_v(k).** Proof: h(k) is the mean of q under weights proportional to (1 − q)^k. One more failure multiplies the weights by (1 − q), which decreases in q, and by Chebyshev's association inequality the mean of q cannot rise. ∎

`mc` scores a node by h_v · I_v / c_v, where I_v is the Birnbaum importance computed in worlds in which each node gets H = 3 attempts.

## 2. Mathematical results

### 2.1 Independent alternatives (one OR level)

Before the first success, the only thing one can observe is another failure. So every policy is just a fixed sequence of attempts.

**Theorem 1.** Suppose the rates h_i(k) do not increase in k, each attempt on i costs c_i > 0, the first success pays R, and one may stop at any time. Then it is optimal to always try the node with the largest h_i(k_i)/c_i, and to stop once that is below 1/R. The order does not depend on R. [proved]

*Proof sketch.* The value of a sequence is Σ_t S_t (R h_t − c_t), where S_t is the probability that everything before t failed. Swapping two adjacent attempts on different nodes i and j leaves all other terms unchanged and changes the value by S_t (h_i c_j − h_j c_i). So i belongs first exactly when h_i/c_i ≥ h_j/c_j. By DFR the ratios of a single node are already in decreasing order, so sorting all attempts by ratio respects the order within each node, and any finite sequence can be sorted by swaps that never lower the value. In the sorted sequence, attempts with ratio below 1/R at the end contribute negatively and are dropped. Inserting a missing attempt with ratio at least 1/R in its place never lowers the value. Infinite sequences follow by truncation. ∎

**Corollary.** For every success probability P* that the greedy sequence reaches at a break point, its prefix has the least expected cost among all policies that succeed with probability at least P*. [proved, by a Lagrangian argument]

**Theorem 2.** If all costs are 1, greedy on h maximizes P(success within N attempts) for every N. [proved]

*Proof.* The probability that all fail is Π_i S_i(n_i) with Σ n_i = N, whatever the order. The increments of −log S_i do not increase, so this is the maximization of a separable concave function under a sum constraint, where marginal greedy is optimal. The order of the increments is the order of h. ∎ Brute force on 300 random instances agreed up to rounding.

**Counterexample 1: unequal costs with a hard budget.** A costs 1 with h = 0.5 and almost 0 afterwards; B costs 2 with h = 0.9; the budget is 2 and work must finish within it. Greedy on h/c starts with A and can then no longer afford B: 0.5. Doing only B gives 0.9. [proved]

**Counterexample 2: `mc` is not optimal here, even with unit costs.** With independent alternatives the `mc` score is proportional to h_v / (1 − P_v(H)) rather than h_v, so it favours nodes that keep a high rate. Let A be certainly true with q = 0.4, and let B be true with probability 0.45 and then proved with probability 0.99 per attempt. `mc` starts with A, the optimum with B. Success rates for N = 1, 2, 3 are 0.400, 0.640, 0.784 against 0.446, 0.667, 0.800. [proved]

### 2.2 The one-step gain exists only because the horizon is finite

With an unlimited horizon, P(the root can be proved) is a martingale under the beliefs: its expected value after an attempt equals its value before. So the expected one-step gain is exactly zero, and the `mc` score is non-zero only because P_v uses a finite number H of attempts. [proved]

So H is not a detail. It sets the balance between persisting with one node and moving to another. A fixed H = 3 is too short with a large remaining budget and too long with a small one, which is why 0.2 takes the horizon from the budget.

### 2.3 AND routes with repeated attempts and the option to give up

Treat a route as one process and define its index as the best ratio of P(route completed) to expected cost over all policies that may interleave attempts and give up. On 300 random routes of 2–3 nodes [numerical]:

| Quantity | Result |
|---|---|
| The optimal first step is the fail-first node, by (1 − h)/c | 79% of instances |
| One-shot index P/E[C], relative to the optimal index | mean 0.80, minimum 0.19 |
| **Block index** (an attempt limit per node, attempts in blocks, blocks fail-first, best limits) relative to the optimal index | mean 0.994, minimum 0.86 |
| The optimal policy interleaves attempts on different nodes | 1 of 300 |

So "never interleave within a route" is false in general, but the block index loses only 0.6% on average.

### 2.4 How much is left for the choice itself

On small graphs (at most 7 nodes, budget at most 14) we computed the Bayes-optimal policy exactly, with beliefs that match how the instances are generated. Mean gap to the optimum, in percentage points [numerical]:

| Instances | Budget | mc | mc, horizon from budget | one-shot route index, fail first | exact rollout of that index | greedy on h/c, ignoring structure |
|---|---|---|---|---|---|---|
| routes without sharing | 4 | 2.1 | 1.4 | 0.9 | 0.2 | 12.5 |
| | 8 | 1.1 | 0.9 | 0.8 | 0.2 | 9.3 |
| | 14 | 1.0 | 0.9 | 0.9 | 0.2 | 7.3 |
| shared nodes | 4 | 2.4 | 1.9 | 1.5 | 0.2 | 12.9 |
| | 8 | 1.5 | 1.2 | 1.1 | 0.2 | 9.5 |
| | 14 | 1.1 | 0.9 | 1.3 | 0.3 | 7.9 |
| "easy plus risky" AND routes | 4 | 6.2 | 5.0 | 4.1 | 0.3 | 24.5 |
| | 8 | 4.3 | 3.8 | 2.5 | 0.3 | 10.0 |
| | 14 | 1.9 | 1.9 | 1.0 | 0.2 | 4.6 |

If the beliefs are right, better selection can gain only 1–2 points, or about 5 on tight AND routes. Ignoring the structure costs far more.

## 3. The simulation

Seven graph families: the four from `scoring.md` section 8; F5, AND routes worth abandoning (one expensive lemma that looks easy, plus one or two cheap risky ones); F6, hidden obstacles that make lemmas on different routes fail together; F7, graphs that grow through EXPAND, where many proposed routes are useless. There were 7 settings of bias, noise and budget, with 300 instances per family and setting. All policies faced the same hidden worlds and the same outcomes of attempts.

Success rate averaged over the 7 settings, and difference to `mc` in percentage points with 95% intervals [simulation]:

| Policy | What it changes | Success rate | Difference to mc | Worst setting |
|---|---|---|---|---|
| `mc_bh_test` | horizon from the budget, TEST first | 0.486 | +1.82 [+1.35, +2.30] | +1.1 |
| `mc_test` | TEST first | 0.476 | +0.77 [+0.33, +1.20] | +0.3 |
| `mc_bh` | horizon from the budget | 0.474 | +0.53 [+0.20, +0.86] | −0.4 |
| `gsk_test` | block index, TEST first | 0.470 | +0.21 [−0.29, +0.71] | −0.4 |
| `mc_ff` | fail-first inside the chosen route | 0.469 | +0.12 [−0.20, +0.44] | −0.3 |
| `mc_grp` | learns shared obstacles from groups of failures | 0.468 | −0.07 [−0.40, +0.27] | −0.6 |
| `gsk` | block index, no Monte Carlo | 0.466 | −0.25 [−0.67, +0.17] | −1.1 |
| `ro` | rollouts on sampled worlds | 0.462 | −0.61 [−0.99, −0.24] | −1.5 |
| joint calibration, 100 nodes of history | estimates | 0.475 | +0.63 [+0.19, +1.08] | −1.7 |
| Platt calibration, as in 0.1 | estimates | 0.426 | −4.21 [−4.78, −3.64] | −6.7 |
| *ideal calibration (upper bound, not available in practice)* | estimates | 0.493 | +2.52 [+2.09, +2.94] | +0.1 |
| *ideal calibration with `mc_bh_test` (upper bound)* | both | 0.523 | +5.43 [+4.90, +5.96] | +2.5 |
| *oracle: true parameters known (upper bound)* | estimates | 0.679 | +21.10 [+20.42, +21.78] | +15.1 |

The pre-registered criterion asked for at least +2.0 on average, among other conditions. No candidate met it.

In F7, the family with EXPAND, the budget horizon was worse than the fixed one (`mc_bh`: −2.4 ± 1.3). A longer horizon makes existing nodes look better and EXPAND relatively worse.

## 4. Where the potential is

- **Knowing which lemmas are false.** On the development seeds `mc` spent 44% of its attempts on false lemmas; the oracle spent 0.7%.
- **Confidences contain little information about truth.** Even an ideal calibration table regains only about 2.5 points. In our noise model a stated 0.15 meant true in 35% of cases, and a stated 0.95 in 74%. Calibration makes correct use of the information that is there; it cannot create more.
- **Estimates and choice complement each other.** The same selection change was worth +1.8 on default beliefs and +2.9 on top of ideal calibration.
- **Why Platt did harm.** It fitted all attempts together, including those on false lemmas and the late attempts on hard ones, so it estimated a much lower rate than "first attempt on a true lemma". The result was then multiplied by τ, which counted "maybe false" twice.
- **"False" and "hard" look alike.** If one only sees how often attempts failed, the two produce almost the same data. Telling them apart needs direct evidence: counterexamples, refutations, or a later verdict. This is why `pg` records them.
- **Shared obstacles are learned slowly.** If two lemmas of a group fail 6 times each, the probability of a common obstacle rises only from 0.25 to 0.40, because each failure can also be explained by that lemma being false. Learning is fast only once the lemmas are known to be true.

## 5. Recommendations

1. Do not fit calibration per attempt. (Done in 0.2.)
2. Treat gathering information as a main activity: TEST, independent review, and careful records of refutations.
3. Take the horizon from the remaining budget. (In 0.2, when a budget is set.)
4. Do not model shared obstacles until there is good evidence on truth.
5. Do not use rollouts or Thompson sampling by default. Both rely on the belief model, and with biased beliefs they did worse than `mc`.

## 6. Caveats

1. **We wrote the simulator.** The confidence model, the families F5–F7, the test parameters and the quality of EXPAND are assumptions. The oracle's 21 points depend on the share of false lemmas (10–30%) and on the noise.
2. The baseline `mc` does no TEST, while the skill does cheap actions first. So the part of the gain that comes from TEST is probably already there in practice.
3. Effects seen on the development seeds shrank in the main run (the block index went from +1.7 to −0.3). Numbers seen only on development seeds should not be trusted.
4. The exact solutions cover only very small graphs. On larger graphs more may be left for the choice.
5. An attempt could start whenever any budget was left, so the last one could overspend.
6. Theorems 1 and 2 are proved here from scratch, but the facts behind them are classical (Gittins indices, Sidney's decomposition, marginal allocation, reliability theory). We have not checked the original sources for the exact statements, and claim no novelty.
