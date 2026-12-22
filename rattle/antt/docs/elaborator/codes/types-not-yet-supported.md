# The types of fields that `crates/antt-elab/src/matter/not_yet_supported.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `MadeAnew`

What each reading of a text makes for itself.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-call` | `ACall` | a tactic's call | `tactic: NamedItem` |
| `a-form` | `AForm` | an `unfold … in` | none |
| `a-type-of` | `ATypeOf` | the type of a constructor; none: it is short of arguments, or a section | `constructor: Option<NamedItem>` |

## `ReadAgain`

Why a text is read more than once.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `for-each-constructor` | `ForEachConstructor` | constructors share it | none |
| `for-each-declaration` | `ForEachDeclaration` | it stands in the parameters of a block | none |
| `for-each-name` | `ForEachName` | names share it, as in `(x y : A)` | none |
| `in-each-case` | `InEachCase` | a name or `_` on the left covers several cases | none |
| `on-each-side` | `OnEachSide` | it stands under `φ ∨ ψ` | none |
