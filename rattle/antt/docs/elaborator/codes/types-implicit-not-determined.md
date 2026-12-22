# The types of fields that `crates/antt-elab/src/matter/implicit_not_determined.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `NeverInferred`

What is never inferred.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cofibration` | `Cofibration` | a cofibration | none |
| `dimension` | `Dimension` | a dimension: dimension arguments are always written | none |
| `proof-of-a-cofibration` | `ProofOfACofibration` | the proof of a cofibration, which is never written either | none |
| `recursive-field` | `RecursiveField` | a recursive field of a constructor, which no later field's type nor the target can mention | none |
