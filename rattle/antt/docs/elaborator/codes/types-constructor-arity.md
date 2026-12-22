# The types of fields that `crates/antt-elab/src/matter/constructor_arity.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `OutOfOrder`

On which side of its place `{z = p}` or `⦃z = p⦄` stands.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `instance-too-early` | `InstanceTooEarly` | too early, and the field is an instance field, written in `⦃ ⦄` | none |
| `instance-too-late` | `InstanceTooLate` | too late, likewise | none |
| `too-early` | `TooEarly` | the field comes later in the constructor's type: after an explicit field for which no pattern is written yet | none |
| `too-late` | `TooLate` | the field comes earlier in the constructor's type than the patterns before the name reach | none |
