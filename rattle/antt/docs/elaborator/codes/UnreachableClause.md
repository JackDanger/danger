# The findings of the kind `UnreachableClause`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/unreachable_clause.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `match-clause-covers-nothing` | `MatchClauseCoversNothing` | A clause, or a case of an `elim`, has a name or a blank where one above it has a constructor, and those above it leave it no case (the matches specification, 4.9). `clause`: the clause, or the case of an `elim`. | `of: Box<Of>`; `clause: Box<Clause>` |
| `match-unreachable-clause` | `MatchUnreachableClause` | A clause, or a case of an `elim`, can never apply: the index equations of its case refute it, or they have decided another value where its pattern has a constructor (the matches specification, 4.9). `clause`: the clause, or the case of an `elim`. `case`: its case, as a clause's left-hand side. `ruled_out`: why it can never apply. | `of: Box<Of>`; `clause: Box<Clause>`; `case: Box<Skeleton>`; `ruled_out: RuledOut` |
