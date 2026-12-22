# The types of fields that `crates/antt-elab/src/elab/forms/cc.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `BoundOnComputing`

What `cc` computes only within a bound.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-later-type` | `ALaterType` | the reading of the normal form of a type, after two such readings were thrown away | none |
| `constructors-put-in` | `ConstructorsPutIn` | putting the constructors that the equations give into the terms | none |
| `forms-in-between` | `FormsInBetween` | all the forms of terms that come of opening their definitions one at a time | none |
| `kernels-look` | `KernelsLook` | the kernel's look at the terms into which constructors were put | none |
| `normal-forms` | `NormalForms` | all the normal forms of terms | none |
| `one-form` | `OneForm` | the reading of one form of a term or of a type | none |
| `sides` | `Sides` | the normal forms of the sides of the goal and of the equations | none |
| `steps-of-laws` | `StepsOfLaws` | the steps that the laws of constructors take | none |

## `LawOfConstructors`

What `cc` concludes where two applications of constructors have been joined.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `apart` | `Apart` | two constructors are apart: from an equation between them the goal follows | none |
| `equal-fields` | `EqualFields` | the fields of two equal record values, or pairs, are equal | none |
| `injective` | `Injective` | a constructor is injective: the fields of two applications of it are equal | none |

## `MetSoOften`

A bound on what `cc` computes, and how often a call met it.

| Field | Type | What it is |
|---|---|---|
| `bound` | `BoundOnComputing` |  |
| `most` | `u64` | the bound: so many steps |
| `times` | `usize` | how many times the call met it |

## `Needed`

What a call of `cc` needs determined.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `an-entry` | `AnEntry` | an entry of the list | none |
| `an-entry-with-no-instance` | `AnEntryWithNoInstance` | an entry that leaves something open, of which no term of the goal or of the other equations shows an instance | none |
| `the-goal` | `TheGoal` | the goal | none |

## `NotConcluded`

Two applications of constructors that the equations have joined, `from`, of which `cc` did not conclude what a law of constructors might give.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `field-depends-on-an-earlier-one` | `FieldDependsOnAnEarlierOne` | the type of a field depends on an earlier field `field`: the field's two values. | `from: ShownSides`; `field: ShownSides` |
| `path-constructor` | `PathConstructor` | the declaration of their data type has a path constructor | `from: ShownSides`; `data_type: ShownTerm` |
| `proof-is-not-well-typed` | `ProofIsNotWellTyped` | the kernel refused the proof that the two are equal | `from: ShownSides` |
| `proof-takes-an-open-entry` | `ProofTakesAnOpenEntry` | the proof that the two are equal takes an entry of the list that leaves an argument open and cannot be copied | `from: ShownSides` |

## `ShownSides`

The two sides of an equation, said as `left ≡ right`.

| Field | Type | What it is |
|---|---|---|
| `left` | `ShownTerm` |  |
| `right` | `ShownTerm` |  |

## `SidesApart`

A call of `cc` that has left the goal's two sides apart: what it went by, and what it left out.

| Field | Type | What it is |
|---|---|---|
| `left` | `ShownTerm` | the goal's left side |
| `right` | `ShownTerm` | the goal's right side |
| `bounds_met` | `Vec<MetSoOften>` | the bounds of `BoundOnComputing` that were met |
| `literals` | `Option<TwoLiterals>` | if the laws of constructors were broken off: the first two different native literals that the equations had joined |
| `taken` | `Vec<Taken>` | the first equations that were taken, 24 at most; not one that a law gave whose sides are too long to show whole |
| `taken_in_all` | `usize` | how many equations were taken; one that a law gave past those named may have no proof |
| `more_instances_fitted` | `Vec<Quoted>` | the entries of which more instances fitted than were taken, as they are written, each cut after 120 bytes |
| `instances_at_most` | `usize` | how many instances of one entry are taken at most |
| `fields` | `NotLookedInto` | what the look through the fields of the hypotheses that are records could not look into |
| `not_concluded` | `Vec<NotConcluded>` | what was not concluded by the laws of constructors, and why: of the first 6, all but the fields whose values are too long to show whole |
| `not_concluded_in_all` | `usize` | at how many constructors or data types something was not concluded |

## `Taken`

An equation that a call of `cc` took.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `by-a-law` | `ByALaw` | given by a law of constructors `from`: the two applications of constructors that the equations have joined. | `sides: ShownSides`; `law: LawOfConstructors`; `from: ShownSides` |
| `entry` | `Entry` | an entry of the call's list `entry`: as it is written, cut after 120 bytes. | `entry: Quoted` |
| `field` | `Field` | a field that is a path, of a hypothesis that is a record, or of such a field | `field: ShownTerm` |
| `hypothesis` | `Hypothesis` | a hypothesis that is a path `name`: The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name. | `name: Option<NamedItem>` |
| `instance` | `Instance` | an instance of an entry that leaves arguments open: a copy of the entry, with those written in | `instance: ShownTerm` |
| `instance-not-copied` | `InstanceNotCopied` | an instance of an entry that leaves arguments open and cannot be copied `entry`: as it is written, cut after 120 bytes. `sides`: the instance's two sides. | `entry: Quoted`; `sides: ShownSides` |
| `unnamed` | `Unnamed` | a hypothesis that is a path and has no name, as a refusal shows it | `sides: ShownSides` |

## `TriedAgain`

Whether `cc` tried again without one or another of the equations of a proof that the kernel refused.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `not-since-an-entry-waits` | `NotSinceAnEntryWaits` | not at all: an entry leaves an argument open | none |
| `not-since-the-steps-were-spent` | `NotSinceTheStepsWereSpent` | not at all: the first proof spent the steps for that | none |
| `nothing-to-leave-out` | `NothingToLeaveOut` | the proof took no equation | none |
| `without-each` | `WithoutEach` | without each in turn | none |
| `without-some` | `WithoutSome` | without some, until the steps for that were spent | none |

## `TwoLiterals`

Two literals of one type.

| Field | Type | What it is |
|---|---|---|
| `sides` | `ShownSides` |  |
| `numbers` | `bool` | they are numbers: their outermost constructor has one field |
