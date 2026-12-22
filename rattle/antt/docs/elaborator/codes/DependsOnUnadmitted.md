# The findings of the kind `DependsOnUnadmitted`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/depends_on_unadmitted.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `data-type-of-a-constructor-not-admitted` | `DataTypeOfAConstructorNotAdmitted` | A constructor is used whose data type was not admitted. `one_of_several`: several data types declare a constructor of this name, and this one was not admitted. | `constructor: NamedItem`; `data_type: NamedItem`; `one_of_several: bool` |
| `derived-definitions-of-what-was-not-admitted` | `DerivedDefinitionsOfWhatWasNotAdmitted` | A derived definition of a data type that was not admitted is named. | `sort: NamedItem` |
| `derived-definitions-were-refused` | `DerivedDefinitionsWereRefused` | A derived definition of a data type is named, and the type's derived definitions were refused when it was declared. | `sort: NamedItem`; `why: NotYet` |
| `match-needs-derived-definitions-that-were-not-admitted` | `MatchNeedsDerivedDefinitionsThatWereNotAdmitted` | The match needs a definition that antt derives from a data type's declaration (`no_confusion`, `Below` and their like), and those of that type were refused when it was declared (the matches specification, 18.6). `data_type`: the data type. `wanted`: which derived definition the match needs. `asked`: which rule of the matches specification was asking, and which of its premises. | `of: Box<Of>`; `data_type: Box<NamedItem>`; `wanted: Derived`; `asked: Box<Asked>` |
| `not-admitted` | `NotAdmitted` | A name is used that was not admitted; or, of a section of a constructor, its data type was not. (As in all findings of this kind, the name is bare, with no whole name: it stands for nothing in the kernel.) | `item: NamedItem` |
| `opened-record-not-admitted` | `OpenedRecordNotAdmitted` | A front end's `open` names a record that was not admitted. | `record: NamedItem` |
| `type-of-a-constructor-ends-in-what-was-not-admitted` | `TypeOfAConstructorEndsInIt` | A constructor's type ends in an application of a name that was not admitted, so that antt cannot tell whether it spells a path type. `item`: (It stands for nothing in the kernel: `whole()` is `None`.) | `item: NamedItem` |
| `unfolding-of-what-was-not-admitted` | `UnfoldingOfIt` | An `unfolding` line, or an `unfold … in`, names a definition that was not admitted. `item`: (It stands for nothing in the kernel: `whole()` is `None`.) | `item: NamedItem` |
| `where-function-was-not-elaborated` | `WhereFunctionWasNotElaborated` | A term names a `where`-bound function that was not elaborated, for an earlier error in its block. (No text is known to reach it: a block is read no further than its first error.) | `function: NamedItem` |
