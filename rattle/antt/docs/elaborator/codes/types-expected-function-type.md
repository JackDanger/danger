# The types of fields that `crates/antt-elab/src/matter/expected_function_type.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `AtBinder`

A binder of a λ.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `name` | `Name` | a name, or `_` | `written: NamedItem` |
| `pattern-of-a-record` | `PatternOfARecord` | a record's pattern | none |
| `tuple-pattern` | `TuplePattern` | a tuple pattern | none |

## `LeftOver`

The explicit arguments that a call writes beyond what its head takes.

| Field | Type | What it is |
|---|---|---|
| `arguments` | `usize` | how many, the one that is refused among them |
| `head` | `NamedItem` |  |

## `NoArgumentToMatchOn`

What a function type has where an `elim [ … ]` wants an argument to match on.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `at-no-data-type` | `AtNoDataType` | an argument whose type is no data type | `ty: ShownTerm`; `head: HeadKind` |
| `none` | `None` | no explicit argument: what is left of the type after its implicit arguments, and that type's head form | `rest: ShownTerm`; `head: HeadKind` |
| `of-a-binder-sort` | `OfABinderSort` | an argument of one of the three sorts that only a binder ranges over | `sort: BinderSort` |
