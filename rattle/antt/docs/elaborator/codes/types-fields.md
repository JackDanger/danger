# The types of fields that `crates/antt-elab/src/elab/forms/fields.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `CutAt`

The bound for which a walk over the fields of records left fields out.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `records` | `Records` | it enters so many records that have a field at most, and as many with labels and no name, and goes so deep at most `first_not_entered`: the first record that this bound kept the walk from entering. | `most: u32`; `deep: u32`; `first_not_entered: Option<ShownTerm>` |
| `steps` | `Steps` | to see which fields are records took more steps of computing than so many | `most: u64` |

## `NotLookedInto`

What a walk over the fields of records could not look into. A clause of a tactic's finding: it says nothing where there is nothing to say.

| Field | Type | What it is |
|---|---|---|
| `bound` | `Option<CutAt>` | the bound for which the walk left fields out, if it met one |
| `above_type_0` | `Option<ShownTerm>` | the first field that was not entered because its type is a record with a type in it, or one of too many above `Type 0` |
| `sealed` | `Vec<NamedItem>` | The first few abstract definitions of which the type of a root or of a field is a call where the tactic's call stands: such a type may hide a record. |
| `and_more_sealed` | `bool` | there are more such definitions than those. (No word says so.) |

## `Shut`

A goal, or a part of one, is a record with a field that is private to another module: the call cannot build it from its fields.

| Field | Type | What it is |
|---|---|---|
| `record` | `NamedItem` |  |
| `field` | `NamedItem` | the first such field |
