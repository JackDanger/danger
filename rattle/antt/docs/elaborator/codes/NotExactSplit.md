# The findings of the kind `NotExactSplit`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/not_exact_split.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `match-clauses-differ-in-their-number-of-patterns` | `MatchClausesDifferInTheirNumberOfPatterns` | The clauses of a function write different numbers of explicit patterns (the matches specification, 4.1). `clauses`: each clause, with how many explicit patterns it writes. | `of: Box<Of>`; `clauses: Vec<Writes>` |
| `match-not-exact-split` | `MatchNotExactSplit` | At one place some clauses have a constructor pattern and others a tuple pattern (the matches specification, 4.5). `place`: that place: an argument, or a place within its pattern. `with_a_constructor`: the clauses that have a constructor pattern there. `with_a_variable`: the clauses that have a variable or a blank there. `with_a_tuple`: the clauses that have a tuple pattern there. | `of: Box<Of>`; `place: Box<PatPlace>`; `with_a_constructor: Vec<Clause>`; `with_a_variable: Vec<Clause>`; `with_a_tuple: Vec<Clause>` |
