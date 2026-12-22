# The types of fields that `crates/antt-elab/src/matter/boundary_mismatch.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `ComparedOnAFace`

Which two things were compared on a face.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `part-and-an-earlier-part` | `PartAndAnEarlierPart` | a tube, a face or a part of what is written under `former`, and an earlier one of the same | `former: Former` |
| `part-and-the-cap` | `PartAndTheCap` | a tube of a composition, which is written under `former`, and the cap | `former: Former` |
| `term-and-the-faces-of-its-subtype` | `TermAndTheFacesOfItsSubtype` | a term that is checked into a cubical subtype, and what the type requires | none |
| `what-meets-the-boundary-of-its-extension-type` | `WhatMeetsTheBoundaryOfItsExtensionType` | What is checked against an extension (path) type, and what the type requires. `what`: what is checked, as the caller names it: "this λ's body", "the `loop` case". | `what: NotYet` |

## `Plainly`

What a case gives at a face and what is wanted there, both taken with the match's index equations proved by `refl`. As they are compared the two are functions of those proofs, and are printed as that machinery.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `differ` | `Differ` | the two are then printed differently, and otherwise than they are quoted `found`: what the case gives on the face. `required`: what is demanded there. `in_antts_notation`: `required` holds a form that is not known to print as it is written: an abstraction over a dimension, an item with an implicit argument, a projection, a tuple. The sentence says so. | `found: ShownTerm`; `required: ShownTerm`; `in_antts_notation: bool` |
| `printed-alike` | `PrintedAlike` | the two are then printed alike: as they are compared they differ in the equations' proofs alone | `both: ShownTerm` |

## `UnderEquations`

Of a face's refusal at an indexed type.

| Field | Type | What it is |
|---|---|---|
| `proofs` | `Vec<NamedItem>` | the names under which the two values show the equations' proofs |
| `plainly` | `Option<Plainly>` | the two values in plain terms, where that says more than the two as they are quoted |
| `moved` | `bool` | the end point is an `fcoe` or an `hcom`, the two values show a hypothesis, and no motive is written: the advice names a motive and a variable index |
