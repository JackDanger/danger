# The findings of the kind `RewriteNoOccurrence`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/rewrite_no_occurrence.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `axiom-to-open` | `AxiomToOpen` | The list names an axiom, whose calls cannot be opened: it has no body. `axiom`: (`whole()` is `None`: to read the kernel's declaration for it here would add a read to the checked file.) | `axiom: NamedItem` |
| `definition-to-open-does-not-unfold-here` | `DefinitionToOpenDoesNotUnfoldHere` | The list names an abstract definition that does not unfold where the tactic stands. `in_a_signature`: The tactic stands where nothing unfolds: in a declaration's own signature, in a `data` or `record` declaration, or in the parameters of a `mod _` block. Else it stands in a function's body; the signature of a `where`-bound function counts as the body around it. | `definition: NamedItem`; `in_a_signature: bool` |
