# The types of fields that `crates/antt-elab/src/matter/kernel_rejected.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `FaceOfAnExtensionType`

A face `φ ↦ u` of an extension type `(ī : 𝕀) → A [ … ]`, with what the sentence needs to propose other spellings.

| Field | Type | What it is |
|---|---|---|
| `face` | `ShownTerm` | φ |
| `dimensions` | `Vec<NamedItem>` | ī |
| `family` | `Family` | A |
| `body` | `Quoted` | u, as its author wrote it. (Where another front end built the tree, the sentence leaves it as `…`: see `Family::AsPrinted`.) |

## `Family`

The family of an extension type, as a sentence sets it into a spelling that it proposes.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `as-printed` | `AsPrinted` | antt's print of it, where another front end built the tree: that front end's words set into antt's spelling would be neither language | `term: ShownTerm` |
| `as-written` | `AsWritten` | the author's own text | `text: Quoted` |

## `Refused`

A refusal of the kernel's own.

| Field | Type | What it is |
|---|---|---|
| `kind` | `antt_terms::ErrorKind` | the kernel's kind, which is the error's too |
| `sentence` | `NotYet` | what the kernel says, with what antt added where it received the refusal, such as where a limit was met |
| `shows` | `Vec<ShownTerm>` | the terms that the sentence shows, in its order; none where the refusal was printed before it reached the elaborator, as that of a whole declaration is |
| `limit` | `Option<Limit>` | the limit that was met, if the refusal names one |
