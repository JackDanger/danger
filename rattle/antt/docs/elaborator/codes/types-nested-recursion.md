# The types of fields that `crates/antt-elab/src/matter/nested_recursion.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Around`

What stands around the type being declared, which decides what the advice says.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `data` | `Data` | a data type | `named: NamedItem`; `constructors: Vec<NamedItem>` |
| `definition` | `Definition` | a definition, which antt does not look through here | `named: NamedItem` |
| `extension-type` | `ExtensionType` | an extension type: no way round is known | none |
| `pair` | `Pair` | a pair type, `A × B` | none |
| `record` | `Record` | a record type that has a name | `named: NamedItem` |
| `subtype` | `Subtype` | a cubical subtype: no way round is known | none |
| `variable` | `Variable` | a variable: there is no way round | none |

## `Declared`

The types that the declaration, or its `mutual` block, declares. (They are not admitted yet, and have no whole name so far: `whole()` is `None`.)

It holds `Vec<NamedItem>`, and the report writes it as that.
