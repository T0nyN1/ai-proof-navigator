# First use: building the initial theorem network

Goal: before the first attack, put as much of what is already known into the graph as possible. That includes what has been proved, what is in the literature, what is in the library, and which routes are known to fail. The graph then shows the problem, the published results you can use now, and the local work. It is a stock of usable results for choosing routes, not a history of the field. The scoring cannot use knowledge that is not in the graph.

## 1. Fix the root statement

- Write the root's Lean statement and its statement in words, make it compile (`:= by sorry`), register its type fingerprint with `pg audit`, and freeze it.
- List every detail of the statement that could be wrong: whether definitions match the original problem, whether indices start at 0 or 1, truncated natural-number subtraction, division by zero, `sInf`/`sSup` of the empty set, the order of quantifiers. Keep this review with the project's notes.
- It is a good idea to have an independent reviewer (another model or a fresh subagent) repeat this with only the original problem and the Lean statement.

## 2. Bring in the results already in the working directory

Look in this order, and keep the source (file and line) of everything you find:

1. **Lean files.** Build the modules first (`lake build A B`). `pg import --modules A,B` then lists the theorems and checks each one. Without `sorryAx` and with normal axioms it becomes `proved`; with `sorry` it becomes `open`. Files from another Lake project or another Mathlib version cannot be imported directly. Either port them into this project, or add them as `cited` with the project, version and declaration as the source; the audit upgrades them to `proved` after porting.
2. **Registries and lists of obligations**, such as a theorem registry or a list of open proof obligations. A conditional theorem in them is an edge whose glue is already verified: its premises are the unproved assumptions.
3. **Lemmas and proof ideas in notes, reports and drafts.** Add them as `informal` nodes. An edge needs Lean statements at both ends, so formalize the statements before adding the step. State confidences as usual.
4. **Records of earlier failures**: referee comments, counterexamples, retracted claims. Log them on the matching nodes with their source, and keep `refuted` nodes.

**Importing a list.** If the project keeps its results in Markdown or JSON, do not copy them by hand:

```
pg import --list docs/theorems.md --origin local --levels "K=cited,V=informal,X=refuted" --dry-run
pg import --list docs/literature/ --origin literature --levels "strong=cited,weak=external"
```

- **Markdown:** a heading `### <ID> title`, then bullets `- field: value`. Lines below a bullet belong to it. A table row whose first cell is an ID also works. Recognized fields, in English or Chinese: `statement` (陈述), `source` (来源, 引用), `level` (等级), `status` (状态), `origin`, `lean`, `module`, `tags` (标签). Everything else is kept and shown on the board. An ID looks like `LEM-012`; `--id-pattern` changes that, and `--only` picks a subset.
- **JSON:** a list of objects with the same field names and an `id`.
- **Status:** taken from `status`, else from `level` by `--levels` (the longest matching prefix wins), else `informal`. A list can never set `proved`; only `pg audit` does. Map to `cited` only levels that stand for a complete proof you accept, such as a refereed paper you have read or a Lean proof in another project. A proof that exists only on paper in this project stays `informal`.
- **Keeping up:** the list is registered. `pg next` compares it with the graph and raises `BEHIND` for new, changed or removed entries, and `pg sync` brings them in. It does not touch confidences, attempts or routes, does not overwrite a status you changed yourself, and does not delete anything. Lean modules imported with `--modules` are watched in the same way.

A graph made with an earlier version: `pg migrate --dry-run`, then `pg migrate`. It turns `library` nodes without a Lean name into `cited`, and tags such as `literature`, `local`, `业内` or `本地` into origins.

## 3. Outside research

- **Mathlib:** for the root and each first-level premise, check whether the result or something close to it exists (Loogle by type shape, LeanSearch by natural language, `exact?`). Add only what will really be used; do not copy the library into the graph.
- **Literature:** known partial results, special cases, standard methods, and known barriers (why a class of methods cannot work). Give a link and the strength of the evidence for each. Results you accept as proved become `cited` nodes with their source; unreviewed claims become `external` nodes. Enter what can be used for this problem now, not everything ever published on it. A known barrier becomes a failure record on the route it blocks: `--outcome stuck`, with `--cost` and the source and reason in `--lesson`. That cost counts as spent, so set the budget after this step.
- **Earlier formalizations:** check formal-conjectures, Mathlib pull requests and the Lean Zulip for the same or a similar problem.

## 4. First decomposition and confidences

- Propose 2–4 routes to the root that share as little as possible. Write the premises of each route as Lean statements, and try to verify the glue right away.
- If the root is an open problem, compare each leaf with it (`--vs-root`, `--open-problem`). A decomposition into statements that are each as hard as the root is not progress, and the score now says so.
- For each leaf state s_true and s_prove with a reason (`--reason`), and the expected cost of one standard attempt.
- For the few key leaves, have a subagent that has not seen this round's reasoning state confidences independently (`scoring.md`, section 2.3).
- Run `pg score` and `pg render`, show the user `ROUTEMAP.md`, and start the first round once they agree.

## 5. Budget

Building the first graph usually takes one or two long sessions (an assumption). If the research part is large, run subagents in parallel, but watch the total search quota.
