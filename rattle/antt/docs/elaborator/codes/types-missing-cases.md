# The types of fields that `crates/antt-elab/src/matter/missing_cases.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `LeftOut`

A constructor for which an `elim … as` writes no case.

| Field | Type | What it is |
|---|---|---|
| `constructor` | `NamedItem` | the constructor |
| `case` | `Skeleton` | the case to write: its pattern |
