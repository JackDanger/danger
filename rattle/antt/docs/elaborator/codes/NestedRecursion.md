# The findings of the kind `NestedRecursion`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/nested_recursion.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `nested-recursion` | `InsideAnotherType` | A field's type ends in `written`, which holds a type being declared and is headed by something else that a type can be headed by: `node : List T → T`. | `declared: Declared`; `written: Quoted`; `around: Around` |
