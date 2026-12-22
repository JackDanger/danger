# The findings of the kind `ExpectedType`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/expected_type.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `argument-of-a-printed-blank` | `ArgumentOfAPrintedBlank` | An argument of a printed blank, as in `?0 k (i ∨ j)`, has to be typed, and is a dimension, a cofibration or a proof. `blank`: the blank, as it is written. | `blank: Quoted`; `argument_is: BinderSort` |
| `argument-of-a-recursive-field-in-no-universe` | `ArgumentOfARecursiveFieldInNoUniverse` | The type of an argument of a recursive field, a `B` of `(ȳ : B̄) → X ē`, lies in no universe. | `argument: Option<NamedItem>`; `argument_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `b-of-a-v-type-in-no-universe` | `BOfAVTypeInNoUniverse` | The `B` of a V type `V r A B e` lies in no universe. | `b_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `base-of-a-subtype` | `BaseOfASubtype` | The base `A` of a cubical subtype `A [φ ↦ u]` is one of the binder sorts. | `base_is: BinderSort` |
| `binder-sort-as-a-term` | `BinderSortAsATerm` | `𝕀`, `𝔽` or `[φ]` stands where a term's type is synthesized. | `written: BinderSort` |
| `codomain-of-a-function-type` | `CodomainOfAFunctionType` | A function type's codomain is one of the binder sorts. | `codomain_is: BinderSort` |
| `cofibration-as-a-term` | `CofibrationAsATerm` | A cofibration stands where a term's type is synthesized. | none |
| `component-in-no-universe` | `ComponentInNoUniverse` | A component of `×`, or a field's type in `record { … }`, lies in no universe. `labeled`: it is a field's type in `record { … }`; else a component of `×`. | `labeled: bool`; `component_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `family-of-an-extension-type-in-no-universe` | `FamilyOfAnExtensionTypeInNoUniverse` | The family `A` of an extension type `(ī : 𝕀) → A [ … ]` lies in no universe. | `family_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `field-of-a-constructor-in-no-universe` | `FieldOfAConstructorInNoUniverse` | The type of a constructor's field that is not recursive lies in no universe. | `field: Option<NamedItem>`; `field_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `field-of-a-record-in-no-universe` | `FieldOfARecordInNoUniverse` | The type of a field of a `record` declaration lies in no universe. | `field: NamedItem`; `field_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `index-in-no-universe` | `IndexInNoUniverse` | The type of an index of a `data` declaration lies in no universe. | `index: Option<NamedItem>`; `index_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `let-binds-a-binder-sort` | `LetBindsABinderSort` | A `let` binds a dimension, a cofibration or a proof. `annotated`: the `let`'s annotation says so; else its value's type does. | `binds: BinderSort`; `annotated: bool` |
| `line-of-a-coe-in-no-universe` | `LineOfACoeInNoUniverse` | The line of a `coe` is a line of types that lie in no universe. | `line_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `line-of-a-com-in-no-universe` | `LineOfAComInNoUniverse` | The line of a `com` is a line of types that lie in no universe. | `line_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `match-goal-is-a-pretype` | `MatchGoalIsAPretype` | The result type of a match is a pretype: it lies in no universe, so that no motive can be stated for it (the matches specification, 5.1, 15.4). `goal`: the result type. `asked`: which rule of the matches specification was asking, and which of its premises. | `of: Box<Of>`; `goal: ShownTerm`; `asked: Box<Asked>` |
| `not-a-type` | `NotAType` | A term stands where a type is read, and its own type is no universe. | `term: ShownTerm`; `actual: ShownTerm`; `reason: Reason` |
| `parameter-in-no-universe` | `ParameterInNoUniverse` | The type of a parameter of a `data` or `record` declaration lies in no universe. | `parameter: Option<NamedItem>`; `parameter_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `parameter-of-a-block-in-no-universe` | `ParameterOfABlockInNoUniverse` | A parameter that the declarations of a `mod _` block share lies in no universe, and a `data` or `record` declaration stands among them, whose parameter it becomes. | `parameter: Option<NamedItem>`; `parameter_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `signature-is-a-binder-sort` | `SignatureIsABinderSort` | A declared signature is one of the binder sorts. | `signature_is: BinderSort` |
| `type-of-a-data-declaration-ends-otherwise` | `TypeOfADataDeclarationEndsOtherwise` | What stands after the colon of a `data` declaration does not end in `Type ℓ`. The error's place is what it ends in. | none |
| `type-of-a-record-declaration-is-no-universe` | `TypeOfARecordDeclarationIsNoUniverse` | What stands after the colon of a `record` declaration is not `Type ℓ`. | none |
| `type-of-an-axiom-is-a-pretype` | `TypeOfAnAxiomIsAPretype` | The type of an `axiom` is a pretype. The error's place is the type as it is written. `as_written`: The type is a pretype as it is written. Else it becomes one only with the parameters of the `mod _` blocks around the axiom, which lead it. | `axiom: NamedItem`; `as_written: bool` |
| `unfold-in-of-no-type` | `UnfoldInOfNoType` | What follows the `in` of an `unfold … in` that is read as a type is in no universe. `sort`: `None`: it is a pretype. | `sort: Option<BinderSort>` |
