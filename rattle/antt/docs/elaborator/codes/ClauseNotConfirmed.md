# The findings of the kind `ClauseNotConfirmed`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/clause_not_confirmed.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `match-clause-does-not-hold-by-computation` | `MatchClauseDoesNotHoldByComputation` | A clause, read as an equation, does not hold by computation of the function that was compiled from the clauses: its two sides do not convert (the matches specification, 13.7). `clause`: the clause, or the case of an `elim`. `over`: the variables over which the clause is stated. `compared`: the clause's two sides: the function at the clause's patterns, and the body. | `of: Box<Of>`; `clause: Box<Clause>`; `over: Vec<Entry>`; `compared: Box<ComparedAt>` |
