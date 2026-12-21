# The types of fields that `crates/antt-elab/src/matter/constructor_of_wrong_type.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `EndsIn`

Binders of the expected type were peeled for the constructor's missing fields.

| Field | Type | What it is |
|---|---|---|
| `data_type` | `Option<NamedItem>` | the data type that the expected type ends in, where its declaration can be read |
| `refl_at_a_path` | `bool` | the expected type is a path's, and the constructor is `Prim.refl` |

## `Owners`

The data types that declare the candidates of a constructor's name, in the order of their whole names; none, if none of them is admitted.

It holds `Vec<NamedItem>`, and the report writes it as that.

## `TheTwoTypes`

Of a pattern's constructor that is none of the type's: the type that is matched on, and the data types to which the candidates do belong.

| Field | Type | What it is |
|---|---|---|
| `matched_at` | `ShownTerm` | the type that is matched on, as the text has it |
| `quoted` | `bool` | it is written otherwise than by the data type's bare name: so the sentence quotes it |
| `belong_to` | `Vec<NamedItem>` | the data types to which the candidates belong, by their names, each once; none where none was admitted |
| `spelled_alike` | `bool` | one of those is another data type that is spelled as the one that is matched on |
| `reason` | `Reason` | what of the quoted type's names the text cannot write |
