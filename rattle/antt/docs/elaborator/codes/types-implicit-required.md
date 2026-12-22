# The types of fields that `crates/antt-elab/src/matter/implicit_required.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `NotFilled`

Why a look-up fills nothing. `goal` is the type that is wanted, or a premise on the way to it.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `argument-left-open` | `ArgumentLeftOpen` | the goal does not show every argument of the instance | `goal: ShownTerm`; `instance: NamedItem` |
| `binds-a-dimension` | `BindsADimension` | the goal or the instance binds a dimension, a cofibration or a proof of one | `goal: ShownTerm` |
| `differs-from-the-types` | `DiffersFromTheTypes` | what the types say of the argument does not hold of the one instance that fits; `shut`: why that instance does not compute here; empty if the types fix the argument, or if it waits on no definition | `found: ShownTerm`; `shut: Reason` |
| `ends-in-an-argument` | `EndsInAnArgument` | the goal is a function type, and the result type of the instance is one of its arguments or is computed from one, so it may fit the whole or only what that returns | `goal: ShownTerm`; `instance: NamedItem` |
| `goal-names-another` | `GoalNamesAnother` | the goal says what stands for a premise of the instance, and the look-up finds another or none | `instance: NamedItem`; `premise: ShownTerm` |
| `is-private` | `IsPrivate` | what fits holds a private instance, and other modules read the text; `generated`: its name was generated, so no text can write it; `shows`: it is an `abbrev` whose body leads to this private item (for a constructor, its type); `a_type`: that item is a data type or a record | `instance: NamedItem`; `generated: bool`; `shows: Option<NamedItem>`; `a_type: bool` |
| `is-taken-apart` | `IsTakenApart` | the instance fits the goal, an enclosing `elim` with no motive takes it apart, and no other fit equals it | `goal: ShownTerm`; `instance: NamedItem` |
| `none-fits` | `NoneFits` | no instance fits; `premise`: one would, but nothing fits this premise of it | `premise: Option<ShownTerm>` |
| `premise-not-followed` | `PremiseNotFollowed` | the instance may fit a premise of `of` that can lead back to itself and need not get smaller, so its own premise is not looked up; `ring`: the instances on that way, if none of them gets smaller, or else those on one shortest way from `premise` back to `of`; `fits`: another one fits the argument's type | `instance: NamedItem`; `premise: ShownTerm`; `of: NamedItem`; `ring: Vec<NamedItem>`; `fits: Option<ShownTerm>` |
| `two-fit` | `TwoFit` | two fit, and they are not equal | `goal: ShownTerm`; `first: ShownTerm`; `second: ShownTerm` |
