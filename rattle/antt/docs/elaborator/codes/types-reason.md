# The types of fields that `crates/antt-elab/src/matter/reason.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Clause`

One clause of a reason.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `abbreviation-with-a-line` | `AbbreviationWithALine` | Another module's `abbrev` that has an `unfolding` line and does not unfold where the refusal was made, though this module may unfold all that it waits for: a hint that may not bear. `waits_for`: the definitions that must unfold for it to unfold there, which a trial run adds to the `unfolding` line. `passed_on_by`: one of those is named through this module, so the name serves only if the module passes it on as `unfoldable`. `in_a_body`: the refusal stands in a function's body, where an `unfolding` line helps; else in a signature or a `data` or `record` declaration. | `named: NamedItem`; `waits_for: Vec<NamedItem>`; `passed_on_by: Option<NamedItem>`; `in_a_body: bool` |
| `constant-of-a-form` | `ConstantOfAForm` | a stuck constant among the refusal's terms that an `unfold … in` stands for: a hint that may not bear. `named`: the constant, or the `let` by which the terms show it. `waits_for`: the definitions that must unfold for it to compute where the refusal was made, which a trial run adds to the `unfolding` line. | `named: NamedItem`; `by_a_let: bool`; `waits_for: Vec<NamedItem>` |
| `decided-earlier` | `DecidedEarlier` | The first argument in which the two types of a mismatch differ is, in the expected one, an implicit argument that an earlier text has decided: a hint that may not bear. `by`: that text, abridged. `an_end`: that argument is an end of a path. `whole`: that text is headed by the bare name of a constructor of a block around: its whole path. | `implicit: StandsFor`; `by: Quoted`; `an_end: bool`; `whole: Option<Quoted>` |
| `do-not-unfold` | `DoNotUnfold` | The definitions that do not unfold where the refusal was made, with what to do about each sort of them: up to four hints that may not bear, one of them on proofs that `omega` found (`Elab::shut_among`). They are those among the refusal's terms; or, where its terms were not written out, those that the declaration's text has mentioned so far. `may_be_unfolded`: those that this module may unfold, in the order in which they are told. Two that read alike (one name from two modules) are told once, and both are here. `a_trial_unfolds`: the same by their whole names, in the order in which they were met: what a trial run adds to the `unfolding` line. `in_a_body`: the refusal stands in a function's body, where an `unfolding` line helps; else in a signature or a `data` or `record` declaration. `native`: operations of native extensions, which nobody can mark, by their modules. `laws`: which laws to rewrite those by, if there are any. `barred`: those that this module may not unfold, by the modules that declare them. | `may_be_unfolded: Vec<Shut>`; `a_trial_unfolds: Vec<NamedItem>`; `in_a_body: bool`; `native: Vec<OfAModule>`; `laws: Option<NativeLaws>`; `barred: Vec<OfAModule>` |
| `in-words` | `InWords` | a clause that is not converted yet | `said: NotYet` |
| `not-in-scope` | `NotInScope` | the variables that the sentence's terms show and that the text cannot name where the refusal stands | `variables: Vec<Unnamed>` |
| `of-these-kinds` | `OfTheseKinds` | What the kinds of the two types of a mismatch suggest: a hint that may not bear (`Elab::what_the_two_types_suggest`). | `kinds: Kinds` |
| `stand-by-signature` | `StandBySignature` | the definitions behind the refusal's terms that were admitted without their bodies, since they or their `mutual` blocks have holes: a hint that may not bear. `refused`: the body of one of them was refused | `definitions: Vec<NamedItem>`; `refused: bool` |
| `waits-on` | `WaitsOn` | The definition that a type, or a value, waits on, which a computation has come to: a hint that may not bear (`Elab::waits_on`). `of`: what waits on it. `a_trial_unfolds_it`: this module may unfold it, so a trial run can try. | `of: Waits`; `definition: NamedItem`; `remedy: Remedy`; `a_trial_unfolds_it: bool` |
| `what-is-shown` | `WhatIsShown` | what the metavariables that the sentence shows stand for, and where each written `_` whose value it shows got that value (`Elab::whose_blanks`). ALL of them: the words stop at four and at three, and say how many more there are. | `shown: Vec<Shown>`; `decided: Vec<Decided>` |
| `why-different` | `WhyDifferent` | why the solver answered "different": a fact that no later information can change (`Elab::because`) | `why: Box<Solvers>` |

## `Decided`

A written `_` whose value is part of what the sentence shows.

| Field | Type | What it is |
|---|---|---|
| `blank` | `Place` |  |
| `when` | `Option<Stretch>` | the text at whose check it was given its value, where that is known |

## `Edit`

Where to write by hand what a metavariable stands for.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `blank` | `Blank` | the term for that `_` | none |
| `field` | `Field` | `{field = …}` at that constructor | `field: NamedItem`; `constructor: NamedItem` |
| `implicit` | `Implicit` | `{binder = …}` at that `head` | `binder: NamedItem`; `head: NamedItem` |

## `Kinds`

The kinds of the type that a term has and of the one that is expected of it (`Clause::OfTheseKinds`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-fact-about-numbers` | `AFactAboutNumbers` | An order between native numbers is expected; or an equation with a variable, where it or the term's own has an operation on them at an end; or `⊥`, of a term that proves an order or such an equation. `an_equation_for_none`: the term proves an equation, and none is expected. | `an_equation_for_none: bool` |
| `a-function-for-none` | `AFunctionForNone` | the term has a function type, and none is expected | none |
| `a-path-and-an-id` | `APathAndAnId` | one of the two is a path type, and the other the prelude's `Id` | none |
| `a-proof-of-an-equation-for-none` | `AProofOfAnEquationForNone` | the term has a path type, and no extension type is expected | none |
| `arithmetic-in-an-index` | `ArithmeticInAnIndex` | as printed, the two are of one data type, not a built-in one, and first differ at an index where an operation on native numbers has a variable in it | none |
| `no-function-for-a-function` | `NoFunctionForAFunction` | a function type is expected, and the term's type is none | none |
| `no-proof-for-an-equation` | `NoProofForAnEquation` | a path type is expected, and the term's type is no extension type | none |

## `LevelShown`

A level metavariable that a sentence shows.

| Field | Type | What it is |
|---|---|---|
| `shown_as` | `MetaName` |  |
| `solved_to` | `Option<ShownLevel>` | it has been solved since, to a compound level, and a text that is printed as recorded still writes it |
| `stands_for` | `NotYet` |  |
| `at` | `Place` | where it was introduced |

## `NativeLaws`

By which laws to rewrite what a native operation does not compute (`report::native_laws`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `of-its-module` | `OfItsModule` | those that the operation's own module states | none |
| `of-the-numbers` | `OfTheNumbers` | one of the operations is the native numbers', and the set has clauses of none | none |
| `unary-clauses` | `UnaryClauses` | the set `unary_clauses` has clauses of one of the operations | none |

## `OfAModule`

Definitions of one module.

| Field | Type | What it is |
|---|---|---|
| `module` | `NamedItem` |  |
| `definitions` | `Vec<NamedItem>` |  |

## `Origin`

Where a metavariable came from (`meta::Origin`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `blank` | `Blank` | a written `_` | none |
| `compiled` | `Compiled` | a part of what a function or a `mutual` block was compiled to, kept as a definition of its own; `of`: the function in hand when it was made | `of: NamedItem` |
| `component` | `Component` | one field of a record-typed metavariable that was split | `field: NamedItem`; `of: NotYet` |
| `field` | `Field` | an omitted implicit field of a constructor | `field: NamedItem`; `constructor: NamedItem` |
| `hole` | `Hole` | a hole | none |
| `implicit` | `Implicit` | an omitted implicit argument | `binder: NamedItem`; `head: NamedItem` |
| `in-words` | `InWords` | put into words when the metavariable was made | `said: NotYet` |
| `term-that-waits` | `TermThatWaits` | a term whose type antt has not confirmed; `written`: the term, abridged, if it stands in a text | `written: Option<Quoted>` |
| `where-bound` | `WhereBound` | a `where`-bound function | `function: NamedItem` |

## `Reason`

The clauses of a reason, in the order in which they are said. None of them is empty. The first opens with a dash, and each further one is joined by a semicolon, so that they read as one passage (`Legend::then`).

It holds `Vec<Clause>`, and the report writes it as that.

## `Remedy`

What to do about one definition that does not unfold.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-lemma` | `ALemma` | use a lemma: this module may not unfold it | none |
| `if-passed-on` | `IfPassedOn` | it can be unfolded by the name given only if that module passes it on as `unfoldable` | `by: NamedItem` |
| `native` | `Native` | rewrite by a native operation's laws | `laws: NativeLaws` |
| `no-name-to-unfold-it-by` | `NoNameToUnfoldItBy` | antt found no name for this file to unfold it by | none |
| `unfold` | `Unfold` | name it on an `unfolding` line, or in a signature write `unfold … in` | `in_a_body: bool` |

## `Shown`

A metavariable that a sentence shows.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `blank` | `Blank` | a `_` that the author wrote | `shown_as: MetaName`; `at: Place` |
| `hole` | `Hole` | a hole | `shown_as: MetaName`; `at: Place` |
| `introduced` | `Introduced` | what the elaborator introduced | `shown_as: MetaName`; `stands_for: StandsFor`; `at: Place` |
| `level` | `Level` | a level | `level: LevelShown` |

## `Shut`

A definition that does not unfold here and that this module may unfold.

| Field | Type | What it is |
|---|---|---|
| `named` | `NamedItem` |  |
| `block` | `Vec<NamedItem>` | the functions of its abstract `mutual` block, itself among them, if it is one of several: the block unfolds as a whole |

## `Solvers`

Why the solver answered "different" (spec §5.3 steps 4 to 6).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `candidate-refused` | `CandidateRefused` | The kernel refuses the only candidate for `subject`. | `subject: Who`; `said: NotYet` |
| `levels` | `Levels` | Two universe levels have no common solution. | `one: ShownLevel`; `other: ShownLevel`; `stand_for: Vec<LevelShown>` |
| `no-universe` | `NoUniverse` | What was found for `subject` lies in no universe. | `subject: Who`; `family: bool`; `found: Sortless`; `hint: NotYet` |
| `occurs` | `Occurs` | The value of `subject` would have to contain itself. | `subject: Who` |
| `off-its-boundary` | `OffItsBoundary` | The only candidate for `subject`, a path, differs on a face from what the path's type states there. | `subject: Who` |
| `out-of-scope` | `OutOfScope` | The value of `subject` would have to mention `variable`, which it cannot see. `seen_also_by`: the metavariables whose scopes narrowed the subject's by pruning: its value enters theirs. `intersected`: two of its uses, at different arguments, had to be equal, so it cannot use the arguments where they differed. `edit`: where to write a term by hand, if one without the variable is meant. | `subject: Who`; `variable: NamedItem`; `seen_also_by: Vec<Who>`; `intersected: bool`; `edit: Option<Edit>` |
| `universe` | `Universe` | What was found for `subject` lies in another universe than the one that is wanted. `family`: it is a family of types, and the universe is that of its values. | `subject: Who`; `family: bool`; `wants: ShownLevel`; `has: ShownLevel`; `stand_for: Vec<LevelShown>` |

## `Sortless`

What lies in no universe.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cofibrations` | `Cofibrations` | `𝔽` | none |
| `interval` | `Interval` | `𝕀` | none |
| `pretype` | `Pretype` | a pretype | none |
| `proofs` | `Proofs` | a proof sort `[φ]` | none |

## `StandsFor`

What a metavariable stands for.

| Field | Type | What it is |
|---|---|---|
| `a_part` | `bool` | It is what is left of that one after pruning, refining or splitting: "a part of …". Only where a sentence's metavariables are listed (`Shown::Introduced`): a reason of the solver's (`Who`) describes such a remainder by the words that were kept when it was made (`Origin::InWords`), and never sets this. |
| `of` | `Origin` |  |

## `Stretch`

A stretch of the text, which antt writes `3:1–3:20`.

| Field | Type | What it is |
|---|---|---|
| `whole` | `Place` | the whole of it |
| `end` | `Option<Place>` | its end, one past its last character; none for a host's ticket, which is one place |

## `Unnamed`

A variable that a term shows and that the text cannot name.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `bound-as-a-blank` | `BoundAsABlank` | what the text binds as `_`, at `at` | `shown_as: NamedItem`; `at: Place` |
| `dimension` | `Dimension` | a dimension for which the text has no binder | `shown_as: NamedItem` |
| `given-by-an-action` | `GivenByAnAction` | what a nested action `(← t)` of a `do` statement gave | `shown_as: NamedItem`; `action: Quoted`; `to_name_it: NotYet` |
| `hidden-function` | `HiddenFunction` | a function whose clause is being read, which a nearer binder of its spelling hides | `shown_as: NamedItem`; `function: NamedItem` |
| `induction-hypothesis` | `InductionHypothesis` | An induction hypothesis that no pattern has named, where antt could not show the recursive call in its place. `field`: the field whose hypothesis it is; none for the record of hypotheses by which a recursion goes more than one constructor down. `can_be_named`: a pattern can name it, `(y → hy)`, as in a case of an `elim` expression. | `shown_as: NamedItem`; `field: Option<NamedItem>`; `can_be_named: bool` |
| `left-to-a-rest` | `LeftToARest` | a field for which `..` stands in the record's pattern at `at` | `shown_as: NamedItem`; `at: Place` |
| `matched-by-the-clauses` | `MatchedByTheClauses` | An argument of a function defined by clauses, the `argument`-th counting from 1 and including implicit ones, that the clauses match on. It is shown where the match has not reached it yet; the clauses write patterns in its place, so the text has no name for it. | `shown_as: NamedItem`; `argument: u32` |
| `not-lent` | `NotLent` | a variable that a front end binds around its user's text, and for which no name can be written there | `shown_as: NamedItem` |
| `place-of-a-section` | `PlaceOfASection` | the open place of a section, `(◌⊕ b)`, for which the text has no binder | `shown_as: NamedItem` |
| `variable` | `Variable` | any other | `shown_as: NamedItem` |
| `written-elsewhere` | `WrittenElsewhere` | A variable that is shown under a name other than its own; `written`: the name as the text writes it elsewhere, for example further out, in the clause around a `where` block. No pattern passes it over. `hidden_by_a_nearer`: a nearer binder of that spelling, which the text can write, hides it here; this is checked, not assumed. | `shown_as: NamedItem`; `written: NamedItem`; `hidden_by_a_nearer: bool` |

## `Waits`

What waits on a definition (`Clause::WaitsOn`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-type` | `AType` | a type, which was wanted in head form | none |
| `a-value` | `AValue` | a value, which was wanted in head form | none |

## `Who`

A metavariable that a reason is about.

| Field | Type | What it is |
|---|---|---|
| `stands_for` | `StandsFor` |  |
| `shown_as` | `MetaName` |  |
| `at` | `Place` | where it was introduced |
