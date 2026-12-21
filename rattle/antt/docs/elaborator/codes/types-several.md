# The types of fields that `crates/antt-elab/src/elab/forms/several.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `GoesBy`

Something that a tactic's call goes by.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `goal` | `Goal` | the call's goal | none |
| `hypothesis` | `Hypothesis` | a variable in reach `name`: The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name. | `name: Option<NamedItem>` |
| `listed-term` | `ListedTerm` | a term of the call's list `entry`: as it is written, cut after 60 bytes. | `entry: Quoted` |

## `Rewritten`

What a call rewrites.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `the-goal` | `TheGoal` | the goal: `rw L t`, `rw L`; `simp L t`, `simp L` | none |
| `the-type-of-a-hypothesis` | `TheTypeOfAHypothesis` | the type of a term in hand: `rw L at h`, `simp L at h` | none |

## `StuckForm`

A stuck form beneath which the walk does not abstract an occurrence.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `tcoe` | `Tcoe` | a total-space coercion | none |
| `vproj-or-cap` | `VprojOrCap` | a `vproj` or a `cap` | none |

## `TypeOrValue`

A variable's type, or the value that a `let` has bound it to.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `type` | `Type` | its type | none |
| `value` | `Value` | its value | none |
