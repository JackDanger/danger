# The findings of the kind `ScrutineeInCase`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/scrutinee_in_case.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `call-stands-at-the-scrutinee` | `CallStandsAtTheScrutinee` | A recursive call stands in a case of the `elim`, one of whose cases names its induction hypothesis, and the variable is bound outside the function: every call of the function stands at it, though none writes it. The error's place is the call. | `case: Box<Case>` |
| `scrutinee-in-a-recursive-call` | `ScrutineeInARecursiveCall` | The variable is written in an argument of a recursive call, and one of the `elim`'s cases names its induction hypothesis. The error's place is the variable. | `case: Box<Case>` |
| `scrutinee-used-in-a-case` | `ScrutineeUsedInACase` | The variable is written in the case. The eliminator does not put the case's pattern in its place, so it would mean the unmatched value. The error's place is the variable. | `case: Box<Case>` |
