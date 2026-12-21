# The types of fields that `crates/antt-elab/src/matter/type_mismatch.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Bound`

The binders that were peeled off the expected type for a constructor's missing fields, by their names, the outermost first. Said as " (`x`, `y`)" after their number; not at all if none of them has a name.

It holds `Vec<NamedItem>`, and the report writes it as that.

## `FieldElsewhere`

Where the nearest records are that do have a field which one record lacks. Either list is empty where antt found none.

| Field | Type | What it is |
|---|---|---|
| `further_out` | `Vec<NamedItem>` | the last projections of the term, without which it is of such a record |
| `further_in` | `Vec<NamedItem>` | the projections that lead from the term to such a record |

## `FieldNamedBy`

What names a field of a record.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `open` | `Open` | the list of an `open` | none |
| `pattern-of-a-record` | `PatternOfARecord` | a record's pattern | none |
| `projection` | `Projection` | a projection, `.f` or `.3` | none |

## `Fields`

How many fields a constructor has.

| Field | Type | What it is |
|---|---|---|
| `fields` | `usize` | all of them |
| `implicit_left_out` | `usize` | the implicit ones among them that the text leaves out, up to where the refusal was made |

## `FilledByABinder`

A place of a constructor that a binder of the expected type fills.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `next-argument` | `NextArgument` | a path constructor's next argument | none |
| `next-missing-field` | `NextMissingField` | a point constructor's next missing field | none |
| `open-place` | `OpenPlace` | the place that a section leaves open | none |

## `NoDimension`

What stands where a dimension is read.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `another-form` | `AnotherForm` | any other form | none |
| `connection` | `Connection` | `i ∧ j` or `i ∨ j` | none |
| `no-argument` | `NoArgument` | the same, among the arguments of an application at an extension type `nth`: which of the extension type's dimensions, counted from 1. `arity`: the extension type's dimensions. | `nth: usize`; `arity: usize` |
| `no-operand` | `NoOperand` | no explicit argument: `{x = …}` or level arguments, among a section's operands at an extension type | none |
| `no-variable-here` | `NoVariableHere` | a name that is no variable of the context here | none |
| `number` | `Number` | the numeral `0` or `1`, which only another front end makes | `digit: Quoted` |
| `variable-of-an-open-type` | `VariableOfAnOpenType` | a variable whose type is not determined yet; whatever that becomes, it lies in a universe | `waits_on: Box<Open>` |
| `variable-of-another-type` | `VariableOfAnotherType` | a variable of another type | `actual: ShownTerm`; `reason: Reason` |

## `Unleveled`

What takes no level arguments.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `constructor` | `Constructor` | a constructor: they are its data type's | none |
| `hole` | `Hole` | a hole | none |
| `variable` | `Variable` | a variable | none |
| `where-bound-function` | `WhereBoundFunction` | a `where`-bound function: it is at the enclosing declaration's own levels | none |
