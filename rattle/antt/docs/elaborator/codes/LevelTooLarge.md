# The findings of the kind `LevelTooLarge`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/level_too_large.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `inferred-level-beyond-the-bound` | `InferredBeyondTheBound` | A level that the text leaves to antt comes out at `least` or more, which is above `most`, the kernel's bound. | `least: u64`; `most: u64` |
| `level-beyond-the-bound-for-written-levels` | `BeyondTheBoundForWrittenLevels` | A written level, or a part of one, comes out above `most`, the kernel's bound for written levels. | `most: u64` |
