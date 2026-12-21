# The findings of the kind `Unsupported`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/unsupported.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `implicit-binder-inside-a-type` | `ImplicitBinderInsideAType` | An implicit binder `{x : A}` stands in a function type that is no leading part of a declared signature. `binder`: the binder's name, as it is written. | `binder: Option<NamedItem>` |
| `induction-induction` | `InductionInduction` | The type of a parameter or an index of a `data` declaration mentions a type of the same `mutual` block. `member`: the type that is named. | `member: NamedItem` |
| `match-pattern-at-a-pretype` | `MatchPatternAtAPretype` | A constructor pattern or a tuple pattern stands at an argument whose type is a pretype, a cubical subtype say (the matches specification, 15.5). `entry`: the argument at which the pattern stands. | `of: Box<Of>`; `entry: Box<Entry>` |
| `no-decision-over-a-function-field` | `NoDecisionOverAFunctionField` | `discrete_by_fields` of a sort is named, which reaches a recursive field that is a function. | `sort: NamedItem` |
| `pattern-on-a-constructor-being-declared` | `PatternOnAConstructorBeingDeclared` | A pattern names a constructor of the group of declarations that is being declared. | none |
| `refers-to-its-own-declaration-group` | `RefersToItsOwnDeclarationGroup` | A member of the group being elaborated is named where that is no structural call, and no target of a constructor's field. | `member: NamedItem` |
| `type-differs-under-the-faces` | `TypeDiffersUnderTheFaces` | A type that is read once under each of several faces comes out differently, and the readings disagree where two faces meet. (The two may print alike: what differs may be an implicit argument, which is not printed.) `one`: as it comes out under the first face. `other`: as it comes out under the first face that gives another. | `one: ShownTerm`; `other: ShownTerm` |
