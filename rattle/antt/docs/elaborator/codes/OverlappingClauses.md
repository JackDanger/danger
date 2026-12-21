# The findings of the kind `OverlappingClauses`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/overlapping_clauses.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `match-overlap` | `MatchOverlap` | A clause takes all that later clauses match (the matches specification, 4.4). `clauses`: the clause that takes the case, and those later ones. `meant`: a name in the first of them that may have been meant for a constructor. | `of: Box<Of>`; `clauses: Vec<Clause>`; `meant: Option<Box<Meant>>` |
