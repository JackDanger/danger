# The types of fields that `crates/antt-elab/src/matter/internal.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Retired`

What became of an artifact that failed to load and must not be met again (`session::retire_artifact`). `on`: why no marker could be written, in the system's words.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `marked` | `Marked` | a source-only marker stands in its place | none |
| `removed` | `Removed` | no marker could be written, but the file is gone | none |
| `stays-below` | `StaysBelow` | the file lies below the cache, where it stays, and no marker could be written in the cache's own directory to hide it | `on: Box<NotYet>` |
| `stuck` | `Stuck` | neither: the next run will meet the same file | `on: Box<NotYet>` |
