# The types of fields that `crates/antt-elab/src/matter/parse.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `AfterTheLastStatement`

What comes after the last statement of a `do` block.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-line-that-went-on` | `ALineThatWentOn` | something else, and a line behind a `do` block inside the statement was read as part of the statement | none |
| `an-in-on-the-next-line` | `AnInOnTheNextLine` | an `in` at the statements' column, which has ended the block, and the statement is a `let` | none |
| `something-else` | `SomethingElse` | something of which the sentence says nothing | none |
| `the-semicolon-of-a-record` | `TheSemicolonOfARecord` | on the same line, a `;`, which is a record's and has ended the block | none |

## `BarGroup`

A group in square brackets whose parts are set apart by bars.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-system` | `ASystem` | the faces of a system | none |
| `the-cases` | `TheCases` | the cases of an `elim` | none |
| `the-tubes` | `TheTubes` | the tubes of a composition | none |

## `DelimitersCounted`

How the delimiters of an imported syntax were counted to find where a use ends.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `outside-comments-and-quoted-texts` | `OutsideCommentsAndQuotedTexts` | each but those in a comment of antt's and in a quoted text of antt's | none |
| `wherever-they-stand` | `WhereverTheyStand` | each wherever it stands, in a string or a comment of either language too | none |

## `FaultOfAnExtent`

What is wrong with a plug-in's answer on where a use of its syntax ends.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `answered-no-place` | `AnsweredNoPlace` | the byte that it gave is no place in the text behind the opener | `byte: usize` |
| `answered-where-no-closer-stands` | `AnsweredWhereNoCloserStands` | at the byte that it gave the closer does not stand | `byte: usize` |
| `asked-to-read-from-no-place` | `AskedToReadFromNoPlace` | before it answered, it asked antt to read antt text from a byte that is no place in the body | `byte: usize` |
| `refused-at-no-place` | `RefusedAtNoPlace` | it refused the use at a place that is none in the text at or behind the opener `start`: the bytes at which it refused: the first, and the one behind the last. `saying`: what it said. | `start: u32`; `end: u32`; `saying: Box<NotYet>` |

## `MadeFor`

What antt made a segment of a name for.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-body` | `ABody` | `f.@unfolding` | none |
| `a-function-of-a-where-block` | `AFunctionOfAWhereBlock` | `f.@where.g` | none |
| `an-abbrev-of-a-block` | `AnAbbrevOfABlock` | `f.@abbrev` | none |
| `an-unfold-in` | `AnUnfoldIn` | `x.@unfold-1` | none |
| `something-else` | `SomethingElse` | `f.@3`, or another of which the sentence says no more | none |

## `MarksBefore`

What marks stand before, that does not take them.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `an-unfolding-line` | `AnUnfoldingLine` | an `unfolding` line | none |
| `axiom-before-no-signature` | `AxiomBeforeNoSignature` | `axiom` is among them, and no signature follows | none |
| `mark-of-a-body-before-no-definition` | `MarkOfABodyBeforeNoDefinition` | a mark that speaks of a body stands before a declaration that has none | none |
| `no-declaration` | `NoDeclaration` | nothing that a declaration begins with | none |
| `pub-before-a-block` | `PubBeforeABlock` | `pub` is among them, and a `mutual` or a `mod _` block follows | none |

## `NotReadBack`

Why a body that a plug-in gave to the formatter would not be read back as one body.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `begins-a-token-with-the-brace` | `BeginsATokenWithTheBrace` | the syntax opens with `{`, and with the body's first character, `-` or `!`, that makes one token of antt's | `first: Quoted` |
| `ends-early` | `EndsEarly` | read again, it ends at a closer inside it `after`: so many of its bytes stand before that closer. `of`: so many bytes it has. | `after: usize`; `of: usize` |
| `holds-a-forbidden-character` | `HoldsAForbiddenCharacter` | it holds a character that no text of antt's may hold `code_point`: the character's number in Unicode. | `code_point: u32` |
| `refused` | `Refused` | read again, it is refused `saying`: what is said of it. | `saying: Box<NotYet>` |

## `Note`

A note that the parser puts after what it has found, in brackets: a likely cause, or antt's way of what the text may have meant. (An entry of the message's additions: `crate::matter::Added::NotedByTheParser`.)

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `if-meant-as-a-name` | `IfMeantAsAName` | how the reserved word at the error's place is written as a name | `word: Rw` |
| `part-is-no-name` | `PartIsNoName` | a name at or before the error has a part that is no name | `at: crate::message::Place`; `name: Quoted` |
| `read-as-one-name` | `ReadAsOneName` | a name near the error looks like a square bracket set tight against what it holds | `name: Quoted` |
| `read-as-one-name-in-short` | `ReadAsOneNameInShort` | the same, as the layout pass says it, which does not say that `` and `` are characters of names | `name: Quoted` |
| `semicolon-ended-a-do-block` | `SemicolonEndedADoBlock` | the `;` before the record's field that is refused has ended a `do` block | `at: crate::message::Place` |
| `slip-of-form` | `SlipOfForm` | what the text may have been meant for, by its form | `slip: Slip` |
| `stray-sign` | `StraySign` | a sign of antt's own stands where it cannot: what it may have been meant for | `sign: Quoted` |
| `written-so-elsewhere` | `WrittenSoElsewhere` | something at or before the error is written as in another language: antt's way of it | `written: Quoted` |

## `NumeralReadAs`

What a numeral is read as that must fit in 32 bits.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-precedence-level` | `APrecedenceLevel` | the precedence of a fixity line | none |
| `a-projection` | `AProjection` | the number of a positional field | none |
| `a-universe-level` | `AUniverseLevel` | a universe level, or what is added to one | none |

## `Slip`

A slip of form, that no single spelling shows. The lexer, the parser or the scope checker knows it where it refuses the text, and asks for its hint there by name (`crate::habits::of_a_slip`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `as-in-a-records-value` | `AsInARecordsValue` | `record { x as y = e }` | none |
| `as-pattern` | `AsPattern` | `n@(suc m)` in a pattern (the lexer says it of every `@` but a mark's, `x@1`: it cannot tell a pattern from a term) | none |
| `ascription` | `Ascription` | `(e : A)` right of a `=` | none |
| `bare-number` | `BareNumber` | `from M use 0`, `3 : A`, `λ 0. e`, `(0 : A) → B` | none |
| `binders-before-the-colon` | `BindersBeforeTheColon` | `f (x : A) : B`, `f (x : A) = e` | none |
| `braces-after-a-lambda` | `BracesAfterALambda` | `λ { p → a ; q → b }`, `λ where`; `λ {x y}. e`, `λ {x : A}. e` | none |
| `call-after-elim` | `CallAfterElim` | `elim f x [ … ]` | none |
| `call-as-a-cap` | `CallAsACap` | `hcom 0 1 f x [ … ]` | none |
| `colon-set-tight` | `ColonSetTight` | `record { f: A }`, `f: A`, `let x: A = e`, `{x: A} → B`, `λ (x: A). e` | none |
| `comma-in-a-name` | `CommaInAName` | `C[◌,◌] : A` | none |
| `comma-in-a-record` | `CommaInARecord` | `record { f = a, g = b }`, `record { f : A, g : B }`, or nothing between the fields | none |
| `copattern` | `Copattern` | `p .f = e`, `f .n x = e` | none |
| `data-with-no-type` | `DataWithNoType` | `data T = A \| B`, `data T where` | none |
| `dotted-label-in-a-literal` | `DottedLabelInALiteral` | `record { p.x = e }` | none |
| `empty-parentheses-after-a-name` | `EmptyParenthesesAfterAName` | `s.len()`, `f()` | none |
| `function-type-in-the-middle` | `FunctionTypeInTheMiddle` | `⌜ (x : A) → B ⌝` | none |
| `in-ends-a-statement` | `InEndsAStatement` | `let x = a in` before the next statement of a `do` block | none |
| `instance-brackets-after-a-lambda` | `InstanceBracketsAfterALambda` | `λ ⦃x y⦄. e`, `λ ⦃x : A⦄. e` | none |
| `instance-of-another-form` | `InstanceOfAnotherForm` | a block under `instance`, `instance m : T where`, a field `instance f : A` | none |
| `leading-bar` | `LeadingBar` | `\| p = e`, `\| c : T` | none |
| `let-of-a-function` | `LetOfAFunction` | `let f x = e` | none |
| `let-of-two` | `LetOfTwo` | `let x = a`, and then a second binding or a type, where `in` is wanted | none |
| `let-with-no-in` | `LetWithNoIn` | `let x = a` at the end of a clause | none |
| `or-pattern` | `OrPattern` | `elim e [ p \| q ↦ a ]`, `f (p \| q) = a` | none |
| `pasted-mark` | `PastedMark` | `record { ‹private a.R.f› = e }` | none |
| `section` | `Section` | `(a +)`, `(+ a)` | none |
| `several-in-a-brace` | `SeveralInABrace` | `r { f = a; g = b }`, `f {x = a, y = b}` | none |
| `several-names-before-a-colon` | `SeveralNamesBeforeAColon` | `x y : A` or `x, y : A`, as fields or as a signature | none |
| `two-braces` | `TwoBraces` | `{{x : A}} → B`, `f {{x = e}}` | none |
| `unnamed-in-braces` | `UnnamedInBraces` | `f {suc n} = e`, `f {g x}`, `f {A x} = e` | none |
| `unnamed-in-instance-brackets` | `UnnamedInInstanceBrackets` | `⦃C A⦄ → B`, `f ⦃g x⦄` | none |

## `Token`

A token, as a sentence of the reader's names it.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `block-end` | `BlockEnd` | the end of a block | none |
| `block-start` | `BlockStart` | the start of a block | none |
| `comma` | `Comma` | a comma | none |
| `dot` | `Dot` | the binder dot | none |
| `end-of-file` | `EndOfFile` | the end of the file; or ends of blocks with nothing after them | none |
| `end-of-the-term` | `EndOfTheTerm` | the end of a term that is read by itself, where the text goes on | none |
| `hole` | `Hole` | a hole, with a name or without | `text: Quoted` |
| `hole-close` | `HoleClose` | the closer of a hole with contents | none |
| `hole-open` | `HoleOpen` | the opener of a hole with contents | none |
| `left-brace` | `LeftBrace` | a left brace | none |
| `left-instance-bracket` | `LeftInstanceBracket` | the opener of instance brackets | none |
| `left-parenthesis` | `LeftParenthesis` | a left parenthesis | none |
| `name` | `Name` | a name | `text: Quoted` |
| `new-declaration` | `NewDeclaration` | a line at the block's indentation | none |
| `numeral` | `Numeral` | a numeral | `text: Quoted` |
| `projection` | `Projection` | a projection, by name or by number | `text: Quoted` |
| `qualified-name` | `QualifiedName` | a name of two or more segments | `text: Quoted` |
| `quoted-text` | `QuotedText` | a quoted text, with its quotes | `text: Quoted` |
| `right-brace` | `RightBrace` | a right brace | none |
| `right-instance-bracket` | `RightInstanceBracket` | the closer of instance brackets | none |
| `right-parenthesis` | `RightParenthesis` | a right parenthesis | none |
| `semicolon` | `Semicolon` | a semicolon | none |
| `syntax-body` | `SyntaxBody` | what stands between the delimiters of an imported syntax | none |
| `syntax-delimiter` | `SyntaxDelimiter` | the opener or the closer of an imported syntax | `text: Quoted` |
| `word` | `Word` | a reserved word or sign, in antt's own spelling | `word: Rw` |

## `Wanted`

What the grammar wants at a place.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-binder-or` | `ABinderOr` | a binder, or the word that ends the binders | `stop: Rw` |
| `a-block` | `ABlock` | a block | none |
| `a-brace-group-of-arguments` | `ABraceGroupOfArguments` | a brace group after a function: an implicit argument by name, or level arguments | none |
| `a-cofibration` | `ACofibration` | a cofibration | none |
| `a-constructor-name` | `AConstructorName` | a constructor's name | none |
| `a-declaration` | `ADeclaration` | a declaration | none |
| `a-dimension` | `ADimension` | a dimension | none |
| `a-field-name` | `AFieldName` | a field's name | none |
| `a-field-of-the-record` | `AFieldOfTheRecord` | a field's name in the list of an `open` | none |
| `a-lambda-binder` | `ALambdaBinder` | a binder of a λ | none |
| `a-lambda-binder-before-a-bind` | `ALambdaBinderBeforeABind` | a binder of a λ, before the `←` of a `do` block's line | none |
| `a-lambda-binder-or-the-dot` | `ALambdaBinderOrTheDot` | a binder of a λ, or the dot that ends the binders | none |
| `a-line` | `ALine` | a line, `(i. A)` | none |
| `a-motive-after-as` | `AMotiveAfterAs` | a motive, after the `as` of an `elim` | none |
| `a-numeral-after-plus-in-a-level` | `ANumeralAfterPlusInALevel` | a numeral, after the `+` of a level | none |
| `a-path` | `APath` | a path of names | none |
| `a-precedence-level` | `APrecedenceLevel` | the precedence of a fixity line | none |
| `a-term` | `ATerm` | a term, where one is read by itself | none |
| `a-universe-level` | `AUniverseLevel` | a universe level | none |
| `an-atomic-expression` | `AnAtomicExpression` | an expression that needs no brackets | none |
| `an-expression` | `AnExpression` | an expression | none |
| `arrow-after-the-binders` | `ArrowAfterTheBinders` | the `→` after binders at the start of an expression | none |
| `binder-of-a-field` | `BinderOfAField` | behind a field's label and `as`: the name by which the later fields mention the field | none |
| `bound-dimension` | `BoundDimension` | the dimension that `∀` binds | none |
| `brace-of-a-record` | `BraceOfARecord` | the brace after the word `record` | none |
| `bracket-beginning` | `BracketBeginning` | the bracket that begins a group of parts set apart by bars | `group: BarGroup` |
| `dimension-binder-of-a-line` | `DimensionBinderOfALine` | the dimension that a line binds | none |
| `dimension-binder-of-a-tube` | `DimensionBinderOfATube` | the dimension that a tube binds | none |
| `dot-after-the-bound-dimension` | `DotAfterTheBoundDimension` | the dot after the dimension that `∀` binds | none |
| `dot-after-the-dimension-binder` | `DotAfterTheDimensionBinder` | the dot after the dimension that a line binds | none |
| `end-of-file` | `EndOfFile` | the end of the file | none |
| `end-of-the-term` | `EndOfTheTerm` | the end of a term that is read by itself | none |
| `end-of-the-use-line` | `EndOfTheUseLine` | the end of the tree of a `use` line that is read by itself, where the text goes on | none |
| `first-word-of-an-import-line` | `FirstWordOfAnImportLine` | the word that begins an import line which is read by itself | none |
| `level-parameter-names` | `LevelParameterNames` | the names of level parameters | none |
| `name-after-let-instance` | `NameAfterLetInstance` | the name after `let instance` | none |
| `name-in-instance-brackets` | `NameInInstanceBrackets` | a name in instance brackets | none |
| `name-of-a-child-module` | `NameOfAChildModule` | the name of a `mod` line | none |
| `name-of-a-data-type` | `NameOfADataType` | the name after the word `data` | none |
| `name-of-a-record` | `NameOfARecord` | the name after the word `record` of a declaration | none |
| `name-of-a-set` | `NameOfASet` | the name of a `ruleset` | none |
| `name-of-an-implicit` | `NameOfAnImplicit` | the name in a λ's braces | none |
| `name-of-an-implicit-argument` | `NameOfAnImplicitArgument` | the name in the braces of an argument | none |
| `name-to-bind` | `NameToBind` | the name after the `=` in a λ's braces | none |
| `name-to-bring-it-in-as` | `NameToBringItInAs` | the name after the `as` of a `use` line | none |
| `name-to-open-it-as` | `NameToOpenItAs` | the name after the `as` in the list of an `open` | none |
| `names-of-an-implicit-binder` | `NamesOfAnImplicitBinder` | the names in the braces of a binder | none |
| `names-of-the-definitions-to-unfold` | `NamesOfTheDefinitionsToUnfold` | the names after `unfolding` or `unfold` | none |
| `operator-names-of-a-fixity` | `OperatorNamesOfAFixity` | the operators of a fixity line | none |
| `start-of-the-file` | `StartOfTheFile` | the start of the file | none |
| `the-list-of-an-open` | `TheListOfAnOpen` | `use` and its brace, behind the value of an `open` | none |
| `times-after-the-sigma-binder` | `TimesAfterTheSigmaBinder` | the `×` after a binder in the middle of an expression | none |
| `what-a-let-binds` | `WhatALetBinds` | what a `let` binds | none |
| `what-an-opened-field-brings` | `WhatAnOpenedFieldBrings` | what follows the field's name on an `open` line of a record's body | none |
| `word` | `Word` | one reserved word or sign | `word: Rw` |
