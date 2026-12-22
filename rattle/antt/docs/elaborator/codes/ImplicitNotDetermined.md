# The findings of the kind `ImplicitNotDetermined`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/implicit_not_determined.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `argument-of-an-instance-not-determined-by-its-result` | `ArgumentOfAnInstance` | An argument of a definition that is marked `instance`, which its result type does not determine. The error's place is its binder. `argument`: the binder's name, if it has one. | `instance: NamedItem`; `argument: Option<NamedItem>` |
| `implicit-argument-that-is-never-inferred` | `ArgumentThatIsNeverInferred` | An implicit argument or field that is never inferred, whatever stands after it. The error's place is its binder. `argument`: the binder's name. `of`: what the signature declares; for a constructor's field, the type that it builds. | `argument: NamedItem`; `of: NamedItem`; `it_is: NeverInferred` |
| `implicit-argument-with-no-name-not-determined` | `WithNoName` | An implicit argument or field that has no name, so that no use can write it, and that the types around it do not determine. The error's place is its binder. `of`: what the signature declares; for a constructor's field, the type that it builds. | `of: NamedItem` |
| `instance-ends-in-an-argument` | `InstanceEndsInAnArgument` | The result type of a definition that is marked `instance` is one of its arguments or is computed from one. The error's place is that argument's binder. | `instance: NamedItem`; `argument: NamedItem` |
