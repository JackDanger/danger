# The types of fields that `crates/antt-elab/src/elab/forms/simp/reify.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Outside`

Why `reify` does not take a goal.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `counts-otherwise` | `CountsOtherwise` | Atoms 0 and 1 are not looked up as the outermost element of that field and the next. | `of_type: ShownTerm` |
| `has-a-private-field` | `HasAPrivateField` | A record type of the goal has a field that is private to another module. | none |
| `line-varies` | `LineVaries` | A path lies over a line of types that varies. | none |
| `names-a-field` | `NamesAField` | A path's right end, or the type of a field, names another field. | none |
| `names-its-expression-again` | `NamesItsExpressionAgain` | A path's left end names the expression on which it is stuck in another place too. | none |
| `no-list` | `NoList` | The type of the field in which atoms are looked up is no type of lists, or its elements are not of the type of the evaluator's values. | `of_type: ShownTerm` |
| `no-plain-data` | `NoPlainData` | The type of an expression is no data type, or has an index or a path constructor. | `of_type: ShownTerm` |
| `nothing-tells` | `NothingTells` | No path is stuck on the field, and its type is no type of lists. | `of_type: ShownTerm` |
| `too-many-fields` | `TooManyFields` | The goal has more fields than `reify` reads, those of the records in it counted. | `most: u64` |
| `two-paths-tell` | `TwoPathsTell` | Two paths are stuck on one field. | `of_type: ShownTerm` |
