# The types of fields that `crates/antt-elab/src/matter/any_tactic.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Recurs`

A function that was being computed.

| Field | Type | What it is |
|---|---|---|
| `function` | `NamedItem` |  |
| `opened` | `bool` | it is no `abbrev`: an `unfolding` line or an `unfold … in` has opened it |
| `of_another_library` | `bool` |  |
