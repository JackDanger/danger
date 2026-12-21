# The types of fields that `crates/antt-elab/src/matter.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Added`

What was done to a message after it was made of its matter, as data: each is done again by `Added::apply`, so that the audit can hold the message to it. Most add a clause; one strengthens a hint; one takes hints back, which the matter still holds: whoever reads a matter reads these with it. A change that has no variant here marks the message instead (`crate::message::Message::since`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-guess-was-held-back` | `AGuessWasHeldBack` | The line under a refusal of `search` whose last search, which takes a function apart, was wanted and not made: others read the term, or the goal may hold data. | none |
| `a-library-has-the-name` | `ALibraryHasTheName` | The advice, before any other, on a name that is not in scope: the `use` lines that would bring it (`crate::session::tell_where_names_are`). `name`: as the file is to write it once a line is added. `respelled`: the text spells it otherwise. `on_a_line`: a `use` line asks another module for it. `lines`: the likeliest first. | `name: NamedItem`; `respelled: bool`; `on_a_line: bool`; `lines: Vec<crate::message::Import>` |
| `a-motive-binds-the-indices-first` | `AMotiveBindsTheIndicesFirst` | The aside on a mismatch in the motive of an `elim … as`, where the motive is a λ that binds no more names than the scrutinee's type has indices, and holds no `elim` (`a_motive_binds_the_indices_first`). `indices`: how many indices that type has. | `indices: usize` |
| `a-path-of-paths-is-a-square` | `APathOfPathsIsASquare` | The advice at an end of a path constructor's type `x ≡ y`, which may itself be a path: it is a λ, a definition, or a constructor without its dimensions. | `declared: NamedItem` |
| `a-trial-bore-the-hint-out` | `ATrialBoreTheHintOut` | A trial run of the declaration with these definitions added to its `unfolding` line was refused no more. So each hint of the matter that advises to unfold all of them, and perhaps others, is borne out (`reason::Clause::DoNotUnfold`, `reason::Clause::WaitsOn`, `reason::Clause::AbbreviationWithALine`, in any finding that holds a reason): it is no longer a hint that may not bear, and leads the message's lines. Printed as one string the message reads as before: only the order of its lines changes. `unfolded`: What the run added to the line, in the order in which it was asked for. Each is spelled as the declaration's own line can write it, where antt knows such a name, else by its whole name (`report::Asked::written_as`). In a host's group it is the name as declared, and nothing has tested whether the host's text can write that. | `unfolded: Vec<NamedItem>` |
| `an-argument-is-bound-as-a-blank` | `AnArgumentIsBoundAsABlank` | The line under a refusal of a tactic that goes by the hypotheses, where the text around the call binds an explicit argument as `_`. | none |
| `an-entry-leaves-fields-open` | `AnEntryLeavesFieldsOpen` | The sentence in front of a tactic's refusal, on an entry of its list that has a blank of which some fields are decided and others not. | `entry: Quoted` |
| `an-instance-was-looked-up` | `AnInstanceWasLookedUp` | The advice after two types that differ in an instance argument which was looked up, and can be left to the types. | `binder: NamedItem`; `head: NamedItem` |
| `another-call-gave-up` | `AnotherCallGaveUp` | A line under the refusal of a `first_of`, on another of its calls, which stopped at a bound of its own: at this count, if it is one of `grind`'s (`too_deep`: at the depth of a case split). | `called: NamedItem`; `count: Option<crate::elab::forms::grind::told::Count>`; `too_deep: bool` |
| `hints-on-unfolding-dropped` | `HintsOnUnfoldingDropped` | The matter's hints on definitions that do not unfold, or that a type waits on, were taken out of the words again: all of them, or only the one on native operations, as `why` says. | `why: WhyDropped` |
| `hypotheses-had-no-instance` | `HypothesesHadNoInstance` | The line under a refusal of `grind`, on hypotheses of which its first search took no instance. It is no advice: such a hypothesis is often idle. | `hypotheses: Vec<Quoted>` |
| `in-one-of-the-cases-covered` | `InOneOfTheCasesCovered` | The aside on a refusal in a clause, or in a case of an `elim`, that stands for several cases (`in_the_case`). `case`: the case in which it was refused. `unnamed_parts`: it shows a part under a name that no text gave it. | `case: Box<crate::matter::matches::Skeleton>`; `unnamed_parts: bool` |
| `last-tries-were-left-out` | `LastTriesWereLeftOut` | The line under a refusal of a call whose `steps n` is below the default, where a last try was due. | none |
| `long-sides-are-shown-computed` | `LongSidesAreShownComputed` | Of a refusal's two sides, one of them long, each that is much shorter when computed is shown so, as a hole's goal is, and a remark says so. A blank in it stays a blank. The clause in front on where the two differ as printed is made anew, of the two as they are now shown. The matter holds them as they were stated. `one`: the first side, as it is now shown. `terms`: those of the two that gave way, and the refusal's other long terms that did. | `compared: Compared`; `one: Side`; `other: Side`; `terms: Vec<ShownComputed>` |
| `long-terms-are-shown-computed` | `LongTermsAreShownComputed` | Long terms of a refusal are shown computed, as a hole's goal is, and a line says so. The matter holds them as they were stated. | `terms: Vec<ShownComputed>` |
| `names-as-with-these-lines` | `NamesAsWithTheseLines` | A line after what was found: the `use` lines with which the terms read back as they are shown. | `lines: Vec<crate::message::Import>` |
| `noted-by-the-parser` | `NotedByTheParser` | A note in brackets after a syntax error (`Parser::err_in` and its like). | `note: crate::matter::parse::Note` |
| `noted-by-the-scope-checker` | `NotedByTheScopeChecker` | A likely cause, which the scope checker puts after what the operator parser has found: where it has a sequence resolved (`Scoper::resolve_seq`), and where it comes back from a λ, `let` or `do` that ends one (`scope::noting_how_far_a_tail_reaches`). | `note: crate::matter::scope::Note` |
| `of-a-whole-path` | `OfAWholePath` | The advice behind the refusal of a dotted name that may be meant for a module's whole path, where a line wants one kind of thing: a definition after `unfolding` or `unfold … in`, a record or a value on an `open` line (`Scoper::or_what_is_in_the_way`). | `path: Box<crate::matter::scope::WholePath>` |
| `sealed-here` | `SealedHere` | The line under a call's refusal on definitions in its terms and types that an `unfolding` line would open. | `definitions: Vec<NamedItem>` |
| `the-call-could-not-compute-with` | `TheCallCouldNotComputeWith` | The sentence in front of a tactic's refusal, on the definitions that stand by their signatures under `--allow-holes` and whose bodies the declaration's check has asked for. Also in front of a mismatch whose sides are stuck on a definition that was refused. `refused`: the body of one of them was refused; else they have holes. | `definitions: Vec<NamedItem>`; `refused: bool` |
| `the-goal-names-what-is-matched-on` | `TheGoalNamesWhatIsMatchedOn` | The aside on a refusal in the body of a case of an `elim x [ … ]`, where `x` is a variable, no motive is written, and the type that the body is checked against names `x`: with no motive that type stays as it is in every case (`the_goal_names_what_is_matched_on`). `matched`: the variable, as the `elim` writes it. | `matched: NamedItem` |
| `the-line-of-a-trial-that-passed` | `TheLineOfATrialThatPassed` | The sentence in front of a declaration's first refusal, where such a run was refused no more and the refusal's own advice names no `unfolding` line. `line`: the names on the run's line, as the file can write them. | `line: Vec<NamedItem>` |
| `the-name-is-a-constructor` | `TheNameIsAConstructor` | The advice at a pattern that is a bare name and does not fit its place: the name is a constructor's, and a variable may have been meant. | `name: NamedItem` |
| `what-a-long-side-computes-to` | `WhatALongSideComputesTo` | The clause in front on a side, computed, where `Added::LongSidesAreShownComputed` does not serve, as where the two would read alike. The clause is antt's own print. | `is: SideIs`; `computed: ShownTerm` |
| `what-a-signature-may-wait-on` | `WhatASignatureMayWaitOn` | The hint after a mismatch or a tactic's refusal in a signature, on the definitions that it may wait on and that no other hint names. | `said: crate::matter::reason::Reason` |
| `what-no-tactic-chooses` | `WhatNoTacticChooses` | The sentence in front of a call's refusal, on a blank or level that was left out outside the call and is still open: no tactic chooses it. `behind`: it may not bear on the refusal, and stands behind it. `at`: none in a text that a host built. `edit`: none if the refusal's own advice has it. | `what: NotYet`; `behind: bool`; `at: Option<crate::message::Place>`; `edit: Option<NotYet>` |
| `what-short-terms-compute-to` | `WhatShortTermsComputeTo` | A clause after what was found, for each short term that the refusal quotes and that reads otherwise when computed, as a hole's goal is. The clauses are antt's own print. | `terms: Vec<ShownComputed>` |
| `what-the-set-stands-for` | `WhatTheSetStandsFor` | The remark after a refusal of a tactic's run whose place is a set's name in a list of the call. It is about a member, whose name stands in no text: so the remark says what the set stands for there (`Elab::with_what_its_set_stands_for`). `members`: its first members, each as it is written where it is declared. `and_more`: it has more members than those. | `set: Quoted`; `members: Vec<Quoted>`; `and_more: bool` |
| `what-the-text-cannot-name` | `WhatTheTextCannotName` | The clause after a refusal of a tactic or of the compiler of matches, on what its terms show and the text cannot name there: variables, or the constant of an `unfold … in`. | `said: crate::matter::reason::Reason` |
| `what-they-compute` | `WhatTheyCompute` | The clause in front on what the two sides compute to, which the session makes after the task (`report::the_one_pair`, `report::the_two_whole`). Its two terms are new data: the refusal's own are the sides as they are quoted. It is noted only where the clause is those terms' own print; where it is made of their texts, cut or with calls shown, the message stays marked. | `compared: Compared`; `one: Computed`; `other: Computed`; `told: Told` |
| `what-was-searched-computes-to` | `WhatWasSearchedComputesTo` | The line after a tactic's refusal that quotes a long type, or a long part of one, in which it has found nothing: that type computed, as a hole's goal is shown. The session makes it after the task, where it is much shorter than the type as stated and the quote has not given way to the same text. The line is antt's own print: a front end that prints terms its own way makes it from `computed`. | `computed: ShownTerm` |
| `where-the-sides-differ` | `WhereTheSidesDiffer` | The clause in front on where the refusal's two sides first differ as antt prints them: a mismatch's two types (`crate::elab::error::ElabError::with_sides`), or two values, two indices, or the two sides of a comparison that waited (`crate::elab::error::ElabError::beginning_with_where_they_differ`). It brings no new datum: it is made of the two alone, which are the finding's own. It speaks of antt's own print, so a front end that prints terms its own way leaves it out. | `compared: Compared`; `one: Side`; `other: Side` |
| `where-the-sides-differ-further-on` | `WhereTheSidesDifferFurtherOn` | `Added::WhereTheSidesDiffer` of two types that the message's cap has cut: the clause is made of the two printed further, where those show more than the two as they are quoted (`crate::elab::error::ElabError::with_sides_that_part_further_on`). `expected_further`: `expected`, printed further than the message quotes it. `actual_further`: `actual`, likewise. | `expected: ShownTerm`; `actual: ShownTerm`; `expected_further: ShownTerm`; `actual_further: ShownTerm` |
| `where-the-values-differ` | `WhereTheValuesDiffer` | `Added::WhereTheSidesDiffer` of two VALUES, what a case gives at a face and what is required there: "as printed, the two values differ only where one has … (found) … and the other has … (required)" (`begin_with_where_the_values_differ`). | `found: ShownTerm`; `required: ShownTerm` |

## `Compared`

What the two sides are that a refusal holds against each other.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `indices` | `Indices` | two indices of a data type | none |
| `sides` | `Sides` | the two sides of a comparison as the solver recorded them, be they types or values | none |
| `types` | `Types` | two types | none |
| `values` | `Values` | two values of one type | none |

## `Computed`

One side of a refusal, as the clause on what the two compute to tells it.

| Field | Type | What it is |
|---|---|---|
| `is` | `SideIs` |  |
| `term` | `ShownTerm` | what is told of it: see `Told` |
| `computed` | `bool` | The side was computed. Not so one that holds a hole or something undetermined, be it only a level: it is told as the refusal quotes it. |

## `NamedModule`

A module, which is named as an item is. `whole()` is its whole name, as the session names it, from its library on; `None` of a module that antt has only read the name of and has not found. `spelled()` is what the sentence writes where it stands: the whole name, a path as a line of the file writes it, or the last name alone. `module()` is `None`.

It holds `NamedItem`, and the report writes it as that.

## `ShownComputed`

A term as a refusal's matter holds it, and as it reads computed (`Added::LongTermsAreShownComputed`, `Added::WhatShortTermsComputeTo`).

| Field | Type | What it is |
|---|---|---|
| `stated` | `ShownTerm` |  |
| `computed` | `ShownTerm` |  |

## `Side`

One side of a refusal, as the refusal quotes it.

| Field | Type | What it is |
|---|---|---|
| `is` | `SideIs` |  |
| `term` | `ShownTerm` | the side, as the refusal's sentence shows it |

## `SideIs`

Which of a refusal's two sides one is.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `earlier-part-of` | `EarlierPartOf` | an earlier tube, face or part of the same | `former: crate::matter::clauses::Former` |
| `expected` | `Expected` | what the place asks for | none |
| `found` | `Found` | what the text has | none |
| `left` | `Left` | the left side of a comparison as the solver recorded it, which may be either of the two that the text compares | none |
| `left-hand-side` | `LeftHandSide` | a clause's left-hand side (13.7) | none |
| `of-another-member` | `OfAnotherMember` | the same parameter at another function of the block | none |
| `of-one-member` | `OfOneMember` | a parameter of the type on which one function of a `mutual` block recurses (11.9) | none |
| `of-the-call` | `OfTheCall` | what a recursive call's own index is (the matches specification, 11.8) | none |
| `of-the-constructor` | `OfTheConstructor` | the index that a constructor's target has | none |
| `of-the-expected-type` | `OfTheExpectedType` | the index that the expected type has | none |
| `of-the-hypothesis` | `OfTheHypothesis` | what the induction hypothesis has there | none |
| `required` | `Required` | what a type requires on a face | none |
| `right` | `Right` | the right side of a comparison as the solver recorded it | none |
| `right-hand-side` | `RightHandSide` | its right-hand side | none |
| `the-cap` | `TheCap` | the cap of a composition | none |
| `this-part-of` | `ThisPartOf` | the tube, the face or the part at the error's place, of what is written under `former` | `former: crate::matter::clauses::Former` |

## `Told`

How much of the two computed sides is told.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `by-the-sentence` | `ByTheSentence` | as `Whole`, and the sentence shows these very terms (`Added::LongSidesAreShownComputed`), so the clause is left to the plain reading | none |
| `the-one-pair` | `TheOnePair` | The two normal forms differ in one pair of parts alone, and the two terms are that pair. `places`: at how many places the sides have it. | `places: usize` |
| `whole` | `Whole` | each term is its side's normal form, whole, or the side as it is quoted (`Computed::computed`) | none |

## `WhyDropped`

Why hints on what does not unfold are taken out of a message.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-trial-passed` | `ATrialPassed` | A trial run with more unfolded got past the refusal. Only the hint on native operations is taken out. | none |
| `no-line-can-help` | `NoLineCanHelp` | Conversion found the two sides different at a pair that no `unfolding` line can change. | none |
| `nothing-stands-between` | `NothingStandsBetween` | Nothing, not even a native operation, was found to stand between the two sides, and neither side failed to compute (a side with a hole counts as it stands). Only the hint on native operations is taken out. | none |
| `nothing-waits` | `NothingWaits` | Computed as far as they go, the refusal's two sides mention no definition and no metavariable of a term (a level may be undetermined), and neither is stuck: nothing in them is left for an `unfolding` line to open. | none |
| `the-note-says-what-to-do` | `TheNoteSaysWhatToDo` | The refusal waits on native operations alone, and the note under it says what to do about those. | none |
