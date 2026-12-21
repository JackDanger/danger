# The findings of the kind `NotStrictlyPositive`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/not_strictly_positive.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `left-of-an-arrow` | `LeftOfAnArrow` | A type being declared stands to the left of an arrow inside a field's type. | none |
| `type-of-a-field-mentions-the-declaration` | `TypeOfAFieldMentionsTheDeclaration` | A field's type mentions a recursive field, or a sort, of the declaration that is being checked. | none |
