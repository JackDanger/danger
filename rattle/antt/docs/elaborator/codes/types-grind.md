# The types of fields that `crates/antt-elab/src/elab/forms/grind/told.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Count`

A count of `grind`'s.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `arguments` | `Arguments` | the arguments of a function that is read as a lemma | none |
| `arithmetic` | `Arithmetic` | the work of the solver for numbers | none |
| `cases` | `Cases` | the cases of `-`, `min`, `max`, `%` and `≢` inside the arithmetic | none |
| `check` | `Check` | the steps for computing the goal and the hypotheses at trial values | none |
| `comparisons` | `Comparisons` | comparisons of terms that differ only in code that is not looked into, and attempts to prove premises as goals of their own | none |
| `depth` | `Depth` | how deep a statement is taken apart | none |
| `instances` | `Instances` | instances of lemmas | none |
| `matches` | `Matches` | the times that a lemma's key is held against a term | none |
| `nesting` | `Nesting` | how deep a computation nests | none |
| `pairs` | `Pairs` | the pairs of parts that are gone through in two values that are to be equal | none |
| `parts` | `Parts` | the parts of one statement | none |
| `reach` | `Reach` | how far from the text, or from the goal, a lemma is taken | none |
| `records` | `Records` | records and pairs opened | none |
| `size` | `Size` | the size of a term that is written into the proof | none |
| `splits` | `Splits` | case splits | none |
| `steps` | `Steps` | the steps that the call may take | `most: u64` |
| `terms` | `Terms` | terms in sight | none |
| `types` | `Types` | the types that are read to see whether they are statements | none |
| `unrolled` | `Unrolled` | the terms split on in one case, past which no term of a recursive type is split on | none |
| `ways` | `Ways` | the ways in which one lemma's key fits the terms in sight | none |

## `FailsAt`

Values at which the goal fails.

| Field | Type | What it is |
|---|---|---|
| `tactic` | `NamedItem` | which found them |
| `part` | `Option<ShownTerm>` | the part of the goal that was to be proved; none where it is too long to show |
| `values` | `Vec<TermAt>` |  |
| `more` | `usize` | how many more terms have a value |
| `shut` | `Option<Shut>` | that part, if the call cannot build it from its fields, and the values are not checked |

## `NotTaken`

What had no instance in the first search.

| Field | Type | What it is |
|---|---|---|
| `hypotheses` | `Vec<Quoted>` | the first few hypotheses, or fields of such, that it read as lemmas |

## `Outside`

A form that is outside what `grind` builds proofs of.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `data-type` | `DataType` | a data type with indices or path constructors | none |
| `goal-over-the-interval` | `GoalOverTheInterval` | a function of a dimension, of a cofibration or of a face's proof | none |
| `type-changes-twice` | `TypeChangesTwice` | a chain of equations that changes type more than once | none |
| `type-not-told` | `TypeNotTold` | a term whose type or parts it cannot work out | none |
| `under-a-binder` | `UnderABinder` | an equation under a function or record type that binds a variable | none |
| `value-to-be-found` | `ValueToBeFound` | a field of the goal that is a value, where no value that was tried proves the later fields | none |

## `TermAt`

A term and the value that it is taken to have; or the two sides of an equation.

| Field | Type | What it is |
|---|---|---|
| `term` | `ShownTerm` |  |
| `value` | `ShownTerm` |  |
