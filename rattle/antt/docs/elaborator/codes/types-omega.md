# The types of fields that `crates/antt-elab/src/elab/forms/omega.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `AtAtoms`

What came of the listed lemmas that are taken at an atom.

| Field | Type | What it is |
|---|---|---|
| `facts` | `usize` | how many facts they brought |
| `wanted` | `Vec<ShownTerm>` | the first few premises that were not proved, so that a lemma which fits an atom was not taken there |
| `more_wanted` | `usize` | how many more there are |
| `cut_at` | `Option<TakenAndTried>` | one of these bounds was met, or the steps for the hypotheses that are functions or for the deep parts of lemmas were spent |
| `stopped_at` | `Option<BoundOfTheLastAttempt>` | The attempt with those facts stopped at this bound: what is told is the attempt before it. |

## `AtomAt`

An atom, a term that `omega` does not look into, with its value in a model.

| Field | Type | What it is |
|---|---|---|
| `atom` | `ShownTerm` |  |
| `value` | `i128` |  |

## `Bound`

A bound that the reading met.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `atoms` | `Atoms` | more atoms than `most` | `most: usize` |
| `cases` | `Cases` | more cases that had to be split than `most` | `most: usize` |
| `facts` | `Facts` | more facts about numbers than `most` | `most: usize` |
| `share` | `Share` | more steps than `most`, which is what `search` gives the attempt that it makes; `search` goes on, and does not show this refusal | `most: u64` |
| `splits` | `Splits` | more case splits in the goal than `most` | `most: usize` |

## `BoundOfTheLastAttempt`

A bound that the attempt which takes sums apart met: more of these than `most`.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `atoms` | `Atoms` | atoms | `most: usize` |
| `facts` | `Facts` | facts about numbers | `most: usize` |
| `splits-made` | `SplitsMade` | case splits to make | `most: usize` |
| `splits-read` | `SplitsRead` | case splits that the goal brings | `most: usize` |
| `steps` | `Steps` | steps for one question to the solver | `most: usize` |

## `KindOfType`

What kind of type a type is, by its head form.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cubical-subtype` | `CubicalSubtype` | a cubical subtype | none |
| `data-type` | `DataType` | a declared data type | `name: NamedItem` |
| `extension` | `Extension` | an extension type of several dimensions | none |
| `function` | `Function` | a function of a term | none |
| `function-of-a-dimension` | `FunctionOfADimension` | a function of a dimension, of a cofibration or of a face's proof | none |
| `path` | `Path` | a path, and not between native numbers; `ends_in`: the type of its ends, if they have one and it is not the native numbers | `ends_in: Option<ShownTerm>` |
| `product` | `Product` | a structural product of so many types | `of: usize` |
| `record` | `Record` | a declared record | `name: NamedItem` |
| `record-type` | `RecordType` | a structural record type with so many fields | `fields: usize` |
| `universe` | `Universe` | a universe | none |

## `NotRead`

What a goal, or a part of one, that `omega` does not read is.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `has-a-private-field` | `HasAPrivateField` | A record one of whose fields is private to another module: no proof of it can be written where the call stands. `kind`: what kind of type it is, where that is known. | `kind: Option<KindOfType>`; `field: NamedItem` |
| `of-a-kind` | `OfAKind` | a type of this kind | `kind: KindOfType` |
| `stuck-on-a-native-operation` | `StuckOnANativeOperation` | stuck on a native operation, which computes at literals alone | `operation: NamedItem` |
| `stuck-on-a-variable` | `StuckOnAVariable` | Stuck on a variable. `splitting_helps`: it is the variable itself that is eliminated, and a text can write it: so it computes once the variable is split into its cases. | `variable: NamedItem`; `splitting_helps: bool` |
| `stuck-on-what-does-not-unfold` | `StuckOnWhatDoesNotUnfold` | Stuck on a definition that does not unfold where the call stands. `in_a_signature`: the call stands in a signature, which is read with nothing unfolded. | `definition: NamedItem`; `in_a_signature: bool` |

## `PartOfTheGoal`

A part of the goal: a field of a record or of a pair, or what a function ends in.

| Field | Type | What it is |
|---|---|---|
| `way` | `Vec<WayStep>` | what one writes after a proof of the goal to come to it |
| `shown` | `ShownTerm` |  |
| `statement` | `usize` | its number among the statements that the goal comes to, from 1 |
| `statements` | `usize` | how many those are |
| `under_a_binder` | `bool` | it lies under a binder of the goal's own |

## `Reading`

What `omega` read before it found no proof.

| Field | Type | What it is |
|---|---|---|
| `part` | `Option<PartOfTheGoal>` | the part of the goal that was to be proved, if it is not the whole |
| `turned` | `Option<ShownTerm>` | what a listed rule has turned the goal, or that part, into |
| `hypotheses_read` | `usize` | hypotheses in reach, binders of the goal's own and entries of the list that were read |
| `from_fields` | `Option<usize>` | how many of those come from the fields of hypotheses that are records, if there was a field or a seal at all |
| `splits` | `usize` | How many case splits it made; what is told is one case of them. (Which case of each is not kept: a case's number says nothing without its split, which is no datum yet.) |
| `apart` | `usize` | hypotheses that were read and share no atom with the goal, directly or through others |
| `untried` | `usize` | groups of those of which it did not find out whether they are absurd by themselves |
| `unread` | `usize` | hypotheses in reach that are no numbers and that it does not read |
| `beyond` | `usize` | hypotheses that were left out because a bound was met in them |
| `fields` | `Option<NotLookedInto>` | what the walk over the fields of records could not look into, if there was a field or a seal at all |
| `multiplying_stopped_at` | `Option<usize>` | The attempt with the products multiplied out stopped at its bound of so many atoms: what is told is an attempt without that. |
| `a_product_was_left_past` | `Option<usize>` | A product came to more than so many monomials, and was not multiplied out. |
| `splitting_stopped_at` | `Option<BoundOfTheLastAttempt>` | The attempt that takes sums apart stopped at this bound: what is told is the attempt before it. |
| `at_atoms` | `Option<AtAtoms>` | what came of the listed lemmas that are taken at an atom, if one fitted an atom |

## `StandsIn`

A variable that stands for a proof of an earlier part of the goal, where a later part that mentions that proof is looked at.

| Field | Type | What it is |
|---|---|---|
| `variable` | `NamedItem` |  |
| `way` | `Vec<WayStep>` | the way to the part whose proof it stands for |

## `TakenAndTried`

How often the lemmas at an atom may be taken for one statement, how often they may lead on to a larger atom, and how many statements of their premises may be tried.

| Field | Type | What it is |
|---|---|---|
| `taken` | `usize` |  |
| `grown` | `usize` |  |
| `tried` | `usize` |  |

## `Untied`

An atom, and a variable that it names.

| Field | Type | What it is |
|---|---|---|
| `atom` | `ShownTerm` |  |
| `variable` | `ShownTerm` |  |

## `WayStep`

A step of the way to a part of the goal.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `field` | `Field` | into a field | `name: NamedItem` |
| `under` | `Under` | under a binder of the goal's own | `binder: NamedItem` |
