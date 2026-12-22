# The findings of the kind `ConstructorOfWrongType`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/constructor_of_wrong_type.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `constructor-at-no-data-type` | `AtNoDataType` | A constructor is checked against something that is no data type. `expected`: the whole type, as it stood before its binders were peeled. `beneath_binders`: binders of the expected type were peeled for the constructor's missing fields: it is what the type ends in that is no data type. `refl_at_a_path`: the expected type is a path's, and the constructor is `Prim.refl`. | `constructor: Box<NamedItem>`; `of: Owners`; `expected: ShownTerm`; `beneath_binders: bool`; `refl_at_a_path: bool`; `reason: Reason` |
| `constructor-of-another-data-type` | `OfAnotherDataType` | A constructor is checked against a data type that does not declare it. `of_the_same_spelling`: one of those data types is spelled like the expected one, and is another. `expected`: the whole type, as it stood before its binders were peeled. | `constructor: Box<NamedItem>`; `of: Owners`; `of_the_same_spelling: bool`; `expected: ShownTerm`; `ends_in: Option<Box<EndsIn>>`; `reason: Reason` |
| `match-wrong-constructor` | `MatchWrongConstructor` | A pattern's constructor is none of the constructors of the data type that is matched on (the matches specification, 4.6, 18.7). `candidates`: what scope checking found for the pattern's name: none is the type's. `data_type`: the data type that is matched on. `constructors`: the constructors that the type has, in the declaration's order. `types`: the type that is matched on, and those to which the candidates belong (boxed: a finding has a largest size). | `of: Box<Of>`; `candidates: Vec<NamedItem>`; `data_type: Box<NamedItem>`; `constructors: Vec<NamedItem>`; `types: Box<TheTwoTypes>` |
