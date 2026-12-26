# What counts as proved: the Lean protocol

The requirement is that every proof rests entirely on Lean and every new theorem is checked by Lean. This file turns that into rules that can be checked automatically.

## 1. What counts as proved

A node or a glue theorem counts as proved only if all of these hold:

1. Its Lean declaration compiles under the project's pinned toolchain (`lake build`).
2. It does not depend on `sorryAx`.
3. Its axioms (from `Lean.collectAxioms`, the same list as `#print axioms`) are only `propext`, `Quot.sound` and `Classical.choice`.
4. The type fingerprint of the declaration matches the one registered in `graph.json`. This prevents proving a statement that was quietly weakened.

The following are forbidden by default. If one is really needed, the user approves it case by case and the report says so:

- new `axiom` declarations;
- `native_decide`, which adds an axiom and trusts the compiler;
- `implemented_by`, `@[extern]` and `unsafe` in the file of a node or glue theorem;
- options that turn off kernel checking, such as `debug.skipKernelTC`.

The last two are found by a text search of the node's and glue's own files, not of everything they import.

## 2. Every node and every edge is a Lean object

- **Open node:** `theorem N17 : <statement> := by sorry`. The statement has to type-check from the start, so a badly typed statement shows up when the node is created.
- **Glue:** `theorem E08 (h0 : type_of% @N3) (h1 : type_of% @N5) : type_of% @N0 := …`. A glue proof may not use `sorry`. The premises may appear only as hypotheses; referring to the `sorry` stub of a node is caught by the axiom check.
- **Proved node:** the same declaration with the `sorry` replaced by a proof. A node can also be derived from verified glue whose premises are all proved.
- **`cited` node:** proved elsewhere, not audited here. The score takes it as given, but it never counts as proved, so the root does not become derivable and no `Final.lean` is written. Give it a Lean statement and a proof, and the audit turns it into `proved`; if that proof breaks later, it falls back to `cited`.
- **`external` node:** an outside claim that has not been formalized. It is scored like an open node, so it does raise P(root), but it never counts as proved, so a route that needs it cannot make the root derivable. For a conditional theorem, state it explicitly with the external result as a hypothesis, and say in the report that it is conditional.

## 3. The audit

`pg audit` builds the modules of all listed declarations. It then runs a Lean metaprogram that prints, for each declaration, the type, its fingerprint, whether it depends on `sorryAx`, and its axioms. For each glue theorem it also checks that the type is "premises → conclusion". `pg` compares the output with `graph.json`:

- recorded as `proved`, but Lean finds `sorryAx`: the status goes back to `open`;
- fingerprint changed: `DRIFT` alert, and the item no longer counts as proved;
- forbidden axiom or construct, or a glue theorem of the wrong type: `TAINTED` alert, and the item does not pass.

The audit looks only at declarations registered in the graph. A `library` node must name a declaration that exists, has no `sorry` and uses only the allowed axioms; otherwise it stops counting. Two statuses are set by hand and not checked: `cited`, which never counts as proved, and `refuted`. To have Lean check a refutation, register the negation as a node of its own, audit it, and compare the two statements before marking the original.

**Lean decides, not the documents.** If the project also keeps a theorem registry, the registry follows the audit: list the axioms of each theorem, and write unproved parts as explicit assumptions.

## 4. Assembling the root, and faithfulness

- When the root is derivable, `pg` writes `Final.lean`. It imports only the nodes and glue that are used, states `theorem <prefix>.Final.root : type_of% @<root> := …`, and is compiled and audited on its own. This closes the gap where each part is fine but the assembled proof leans on a `sorry` stub.
- The root statement is frozen at the start and its fingerprint recorded. Any later change needs the user's agreement and goes into a new node; it does not overwrite the original.
- **Faithfulness review.** A Lean proof guarantees that this Lean statement is proved. It does not guarantee that the statement is the mathematical claim you meant. The root statement, and every external assumption, needs a written item-by-item review: definitions, where indices start, truncated subtraction, empty sets, division by zero, order of quantifiers. This suits an independent reviewer who sees only the original problem and the Lean statement.
- If the target comes from a benchmark with an official checker, also compare against the original statement with that checker.

## 5. Tools

| Tool | Used for | Status |
|---|---|---|
| Lean 4 and Lake (through elan) | building, audit | required |
| Mathlib | library | optional; the first build downloads a cache of several GB, so reuse an existing project's version if you can |
| `exact?`, `apply?`, `aesop`, `omega`, `decide`, `grind`, … | SEARCH and cheap automation | come with Lean or Mathlib |
| `plausible` | TEST: random search for counterexamples | a Mathlib dependency |
| `extract_goal` | turning a stuck subgoal into a new node | comes with Mathlib |
| lean-lsp-mcp | reading goals and diagnostics directly instead of recompiling whole files | optional, recommended; `install.sh --lsp` registers it |
| Loogle, LeanSearch | SEARCH | online services, nothing to install |

## 6. Cost of building

Each node and each glue theorem has its own small file, so a change recompiles only that file and the files that depend on it. One run of the audit program covers all declarations.
