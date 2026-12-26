# Data model of the theorem network

This file defines the proof route map that the skill maintains. The selection rule is in `scoring.md`, the Lean side in `lean_protocol.md`.

## 1. Why an AND/OR hypergraph and not an ordinary directed graph

Proofs branch in two ways, and an ordinary directed graph cannot tell them apart:

- **Conjunction (AND):** "A and B together imply C". Without either one it fails.
- **Disjunction (OR):** "C can be proved by route 1 or by route 2". One success is enough.

In an ordinary graph the edges A→C and B→C could mean either. So the graph is a **directed hypergraph** (B-hypergraph): each edge has one conclusion (head) and a set of premises (tails). Inside an edge the premises are joined by AND; different edges with the same conclusion are joined by OR. This is equivalent to an AND/OR graph, and is the structure used by HyperTree Proof Search (Lample et al. 2022).

**It is a graph with sharing, not a tree.** One lemma can serve several routes, and that is where key nodes come from: once a shared lemma is proved, all those routes benefit; once it is refuted, they all die. The scoring has to handle sharing correctly and cannot compute probabilities as if the graph were a tree (`scoring.md`, section 3).

Cycles are allowed (A implies B and B implies A, for example two equivalent formulations). "Proved" is defined as a least fixpoint: a node is proved if Lean has proved it directly, or if some edge with verified glue has only proved premises. A cycle by itself never makes anything proved.

## 2. Nodes: statements

Each node is a statement, normally the type of one Lean declaration.

| Field in `graph.json` | Meaning |
|---|---|
| `id` | short id, such as `N17` |
| `kind` | `target` (the root), `lemma` (an intermediate statement you proposed), `library` (already in Mathlib), `cited` (proved elsewhere, not audited here), `external` (an outside claim) |
| `origin` | `literature`, `local` or `mathlib`: where the statement comes from. Independent of the status: a published theorem that you have formalized is `proved` with origin `literature`. If it is not set, it follows from the kind; the root is always shown as the problem |
| `vs_root`, `open_problem` | strength compared with the root, and whether the statement is a known unsolved problem (`scoring.md`, section 2.5) |
| `lean_decl`, `lean_module` | full name and module of the Lean declaration; may be empty |
| `lean_type`, `hash` | the elaborated type and its fingerprint, set by the first audit. If the statement changes, the fingerprint changes and the item no longer counts as proved |
| `informal` | the statement in words, one or two sentences |
| `status` | see below |
| `belief` | the scoring parameters: probability of truth and the Beta distribution for provability (`scoring.md`, section 2) |
| `cost` | expected cost of one standard attempt (`scoring.md`, section 2.4) |
| `tags` | techniques and areas, such as `induction`, `p-adic`, `finite-check`. Used to find related failures; the first tag is also the node's group on the board |
| `provenance` | the source (`--source`): a paper with theorem number, a file, a Mathlib name, an EXPAND. Required for `cited` |
| `list` | set when the node came from a registered list: which list, and the state of the entry at the last sync |
| `attempts` | ids of its attempts |

**The status "proved" comes only from Lean:**

| `status` | When |
|---|---|
| `proved` | the declaration compiles, has no `sorry`, uses only `propext`, `Quot.sound` and `Classical.choice`, and its fingerprint matches |
| `library` | a theorem already in Mathlib or another library. You set it and must give its Lean name; the audit checks that it exists, has no `sorry` and uses only the allowed axioms |
| `cited` | proved elsewhere: a published theorem, or a Lean proof in another project. You set it and must give the source. **Scored as given, but never counts as proved**; it becomes `proved` once it is formalized here and passes the audit |
| `refuted` | you set it, after proving the negation in Lean (for example with `decide` on a concrete counterexample). `pg set` does not check it; see `lean_protocol.md`, section 3 |
| `open` | has a Lean statement (a `sorry` stub), not proved yet |
| `informal` | only in words. It cannot take part in the final proof until it is formalized |
| `external` | an outside claim you do not want to rely on yet, such as an unreviewed preprint. Scored like an open node, and never counts as proved |
| `archived` | no longer scored, but its history and failures are kept |

## 3. Edges: proof steps

| Field | Meaning |
|---|---|
| `id` | such as `E08` |
| `head` | the conclusion |
| `tails` | the premises. A direct proof is normally an ATTEMPT on the node, not an edge without premises |
| `strategy` | the kind of step: `reduction`, `induction`, `case-split`, `contradiction`, `generalize`, `specialize`, `compactness`, `computation`, … |
| `lean_decl`, `lean_module` | the glue theorem: premises as hypotheses, conclusion as goal, such as `theorem E08 (h0 : P1) (h1 : P2) : C := …` |
| `glue_status` | `verified` (compiles, no `sorry`, normal axioms, right type), `sketch` (an idea, or still has `sorry`), `broken` (found not to hold) |
| `belief`, `cost`, `provenance`, `attempts` | as for nodes |

**The correctness of the reasoning is kept apart from the truth of the premises.** This is the point of using Lean here. The glue of a route can be proved first; then "if P1 and P2 then C" is already a Lean theorem, and all remaining uncertainty is in P1 and P2. Glue is usually easy to check, so a new edge normally has its glue verified before money is spent on the premises.

**A partial proof becomes an edge.** An ATTEMPT that ends with a few `sorry` subgoals is not wasted: use `extract_goal` to turn each subgoal into a node, and rewrite the unfinished proof as the glue of a new edge. This is the main way a failed attempt becomes a new route on the map. `SKILL.md`, section 4, gives the steps.

## 4. Other relations

There are no further edge types; use an edge and its `strategy`:

- **Generalization or specialization:** an edge with one premise, `strategy = specialize`. Proving the general form proves the special case.
- **Equivalent statements:** two one-premise edges in opposite directions.
- **Counterexample:** node status `refuted`, with the counterexample in an attempt. All edges that use the refuted node are dead, but the node stays: it is valuable negative knowledge, often "the intermediate lemma was stated too strongly".

## 5. Attempts: failures are data

Every action on a node or edge leaves a record. The data goes into `graph.json`, a readable note into `attempts/<id>_<target>.md`.

| Field | Meaning |
|---|---|
| `id`, `date` | |
| `target` | id of the node or edge |
| `action` | `ATTEMPT`, `TEST`, `SEARCH`, `EXPAND`, `FORMALIZE`, `GLUE` (`scoring.md`, section 5) |
| `approach` | summary of the idea |
| `differs_from` | how it differs from earlier failures. **Repeating the same idea is not new evidence and should not be done** |
| `elicited` | the confidences stated before the attempt |
| `cost` | what was actually spent |
| `outcome` | `proved`, `partial`, `stuck`, `lean_error`, `budget_out`, `refuted`, `suspect_false`, `test_pass`, `test_fail`, `found`, `not_found`, `expanded`, `formalized`, `glue_failed` |
| `stuck_goal` | the Lean goal at the point where it got stuck |
| `lesson` | one or two sentences: what to remember for similar statements |

**What the next attempt gets to see.** Only diagnostics: the goal, the compiler errors, the type of failure and the `lesson`. **Not the text of the failed proof.** One recent preprint ([Repair, Retry, and the Cost of Hindsight](https://arxiv.org/abs/2610.22698), 2026) reports that showing a model its own failed proof lowers the success rate and leads to copying, while showing only compiler diagnostics avoids this. That is weak evidence.

The types of failure move the beliefs differently. `refuted` is certain. `stuck` and `budget_out` are soft evidence: they lower provability, and slightly lower the probability that the statement is true. `lean_error` mostly points to a formalization obstacle (missing API, type class problems). It counts a quarter as much, and should lead to SEARCH or FORMALIZE rather than to doubts about the mathematics.

## 6. Files

In the directory where `pg init` was run:

```
proofgraph/
├── graph.json          the only structured data: nodes, edges, attempts, beliefs, registered lists
├── ROUTEMAP.md         written by `pg render`: Mermaid graph, best routes, key nodes, next steps
├── BOARD.html          written by `pg board`: the interactive board
├── attempts/           one note per attempt
├── calibration.jsonl   (confidence, outcome) records of this project
└── .audit/             the generated audit file
```

The Lean files go into the Lake project, under the module prefix given to `pg init`: one file per node (`N3.lean`, a `sorry` stub until proved), one per glue theorem (`E0.lean`), and `Final.lean` once the root is derivable.

Calibration records are also appended to a file shared by all projects, `~/.claude/ai-proof-navigator/calibration.jsonl`. It stays on your machine. Set `PG_HOME` to put it elsewhere. Both files contain the full path of the project, so leave `proofgraph/calibration.jsonl` out if you publish `proofgraph/`.

**Lean is the source of truth for the status; `graph.json` holds beliefs and history.** `pg audit` reads the fingerprint, `sorry` use and axioms of every declaration again and corrects `graph.json` where they disagree. This way the notes cannot say "proved" while the Lean file still has a `sorry`.

## 7. Keeping the graph manageable

- Set nodes that are on no promising route to `archived`. Their failures are kept and still show up in `pg failures`.
- `ROUTEMAP.md` leaves out archived nodes, and imported theorems that no step uses. The board shows everything, folded by group.

## 8. The board (`pg board`)

`pg board` writes `graph.json` as a single web page, `proofgraph/BOARD.html`.

- **Self-contained.** The data is embedded as JSON and the page loads nothing from outside, so it works offline. The self test checks both.
- **Language.** The page contains its interface in English and Chinese. `--lang`, the project setting from `pg init --lang`, or `PG_LANG` decides which one it opens in the first time. A choice made on the page is remembered by the browser and takes precedence from then on. Your own statements and notes are never translated.
- **Settings.** The button at the bottom left sets the appearance (system, light, dark), the language, animation and the minimap.
- **Scoring.** By default it runs the same scoring as `pg next` and shows P(root), the budget, alerts, the recommended action and each node's probabilities. `--no-score` skips this.
- **Origin.** Cards are tinted and tagged by origin: the problem, published results, local work, Mathlib. The coloured bar at the left is still the status. Each origin has a filter in the header.
- **Layout.** Within a group, conclusions are above and premises below. An edge is drawn as a junction point below its conclusion, to which the premises connect: "these premises together". A group folds into a card with a status bar and attempt counts.
- **Optional `board` fields.** The graph, nodes and attempts may have a `board` field, which all other commands ignore. It is meant for data imported from other formats:
  - on the graph: `groups` (names and order; without it nodes are grouped by their first tag, and untagged ones by origin; listed results that no step uses yet are kept apart from the routes), `plans` (candidate routes), `scored: false`, `title`, `subtitle`, `expand_default`;
  - on a node: `group`, `level` (a badge), `label`, `fields`;
  - on an attempt: `category`, `label`, `title`, `fields`.
- **Categories of attempts.** Outcomes map to success, partial, failed, refuted, shelved and expansion, each with a colour and a symbol. Imported data can also use `ceiling`, `covered`, `retracted` and `process`.
