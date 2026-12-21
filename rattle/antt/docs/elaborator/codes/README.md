# The codes of antt's findings

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

An error from antt can carry a *finding*: a typed value that says what antt found. A finding is a variant of a Rust enum, with typed fields (`../messages-as-data.md`).
A Rust caller has it from `Message::matter()`; `antt report` writes it under `"matter"` (`../s7-report-and-formatter.md`, 7.2).
Each of antt's own findings has a **code**, which is unique and is never renamed.
A plug-in's findings have codes of their own, and are not listed here.
A refusal that is still made of words alone has no finding, and so no code.

Each kind of error that has findings has a page, and the two largest have five, by the code's first letter. A page has a row for each finding: its code, the variant's name, what it means, and the fields that it holds.
A field's type is as the source writes it; what the types are is told below, under "The types of the fields".
To find a code, search this folder for it with its backticks: its row begins with it.

## By the kind of the error

- [`BoundaryMismatch`](BoundaryMismatch.md)
- [`CannotInfer`](CannotInfer.md)
- [`ClauseNotConfirmed`](ClauseNotConfirmed.md)
- [`ConstructorArity`](ConstructorArity.md)
- [`ConstructorOfWrongType`](ConstructorOfWrongType.md)
- [`DependsOnUnadmitted`](DependsOnUnadmitted.md)
- [`ExpectedDataType`](ExpectedDataType.md)
- [`ExpectedFunctionType`](ExpectedFunctionType.md)
- [`ExpectedRecord`](ExpectedRecord.md)
- [`ExpectedType`](ExpectedType.md)
- [`ImplicitNotDetermined`](ImplicitNotDetermined.md)
- [`ImplicitRequired`](ImplicitRequired.md)
- [`IndexEquationNotSolved`](IndexEquationNotSolved.md)
- [`Internal`](Internal.md)
- [`KernelRejected`](KernelRejected.md)
- [`Layout`](Layout.md)
- [`LevelTooLarge`](LevelTooLarge.md)
- [`MissingCases`](MissingCases.md)
- [`NestedRecursion`](NestedRecursion.md)
- [`NoModule`](NoModule.md)
- [`NotASignature`](NotASignature.md)
- [`NotExactSplit`](NotExactSplit.md)
- [`NotStrictlyPositive`](NotStrictlyPositive.md)
- [`NotStructural`](NotStructural.md)
- [`NotYetSupported`](NotYetSupported.md)
- [`NumeralTooLarge`](NumeralTooLarge.md)
- [`OverlappingClauses`](OverlappingClauses.md)
- [`Parse`](Parse.md)
- [`ResourceLimit`](ResourceLimit.md)
- [`RewriteNeedsPath`](RewriteNeedsPath.md)
- [`RewriteNoOccurrence`](RewriteNoOccurrence.md)
- [`Scope`, codes from `a` to `c`](Scope-a-c.md)
- [`Scope`, codes from `d` to `l`](Scope-d-l.md)
- [`Scope`, codes from `m` to `n`](Scope-m-n.md)
- [`Scope`, codes from `o` to `s`](Scope-o-s.md)
- [`Scope`, codes from `t` to `z`](Scope-t-z.md)
- [`ScrutineeInCase`](ScrutineeInCase.md)
- [`TypeMismatch`, codes from `a` to `c`](TypeMismatch-a-c.md)
- [`TypeMismatch`, codes from `d` to `l`](TypeMismatch-d-l.md)
- [`TypeMismatch`, codes from `m` to `n`](TypeMismatch-m-n.md)
- [`TypeMismatch`, codes from `o` to `s`](TypeMismatch-o-s.md)
- [`TypeMismatch`, codes from `t` to `z`](TypeMismatch-t-z.md)
- [`UnreachableClause`](UnreachableClause.md)
- [`Unsupported`](Unsupported.md)

## Of tactics

A tactic declares the enum of what its own code finds; `crates/antt-elab/src/matter/any_tactic.rs` has what antt finds of a call of any tactic.
Each variant names the error's kind and a class, which a caller can go by without knowing the tactic.
In the report such a finding's fields stand under `"found"`.

- [`src/elab/forms/cc.rs`](tactic-cc.md)
- [`src/elab/forms/grind/told.rs`](tactic-grind.md)
- [`src/elab/forms/grw.rs`](tactic-grw.md)
- [`src/elab/forms/omega.rs`](tactic-omega.md)
- [`src/elab/forms/rw.rs`](tactic-rw.md)
- [`src/elab/forms/several.rs`](tactic-several.md)
- [`src/elab/forms/simp.rs`](tactic-simp.md)
- [`src/matter/any_tactic.rs`](tactic-any-tactic.md)

## The types of the fields

A field holds one of antt's basic data, or a value of a type that is declared by the same macro as the findings. `Box` changes nothing in the report, an `Option` that is empty is `null`, and a `Vec` is a list.
The basic data: `DeclaredSyntax`, `EndingToken`, `ErrorKind`, `FilePath`, `HeldMessage`, `Import`, `ImportRefused`, `ImportedSyntax`, `Limit`, `LimitMet`, `MetaName`, `NamePart`, `NamedItem`, `NotHad`, `NotYet`, `Place`, `Quoted`, `Rw`, `ShownLevel`, `ShownTerm`, `Span`, `WordsOfATactic`, `bool`, `i128`, `u32`, `u64`, `usize`. What each is: `../messages-as-data.md`, section 3; how the report writes it: `../s7-report-and-formatter.md`, 7.2.

A declared type is an enum of *forms*, a struct, or a new name for another type.
The report writes an enum's value as an object with `"form"`, the form's name, beside the form's fields; a struct's as an object of its fields.
A form's name may still change, with a notice: it is not promised as a code is.
What the report writes under `"added"`, beside a finding's fields, is a list of `Added`.

A value does not name its type, and several enums have forms of one name. So to read a value, start from its finding's row, which names the field's type, and look that type up.
To find a type, search this folder for `## ` and then its name in backticks: its section begins so.
Where two types have one name, a field means the one that its own file declares.
(This page lists no type by its name, so that two changes that each add a type can be merged.)

Each file that declares types has a page:

- [`src/elab/forms/cc.rs`](types-cc.md)
- [`src/elab/forms/fields.rs`](types-fields.md)
- [`src/elab/forms/grind/told.rs`](types-grind.md)
- [`src/elab/forms/grw.rs`](types-grw.md)
- [`src/elab/forms/omega.rs`](types-omega.md)
- [`src/elab/forms/rw.rs`](types-rw.md)
- [`src/elab/forms/several.rs`](types-several.md)
- [`src/elab/forms/simp.rs`](types-simp.md)
- [`src/elab/forms/simp/reify.rs`](types-reify.md)
- [`src/matter.rs`](types-matter.md)
- [`src/matter/any_tactic.rs`](types-any-tactic.md)
- [`src/matter/at_a_limit.rs`](types-at-a-limit.md)
- [`src/matter/boundary_mismatch.rs`](types-boundary-mismatch.md)
- [`src/matter/cannot_infer.rs`](types-cannot-infer.md)
- [`src/matter/clauses.rs`](types-clauses.md)
- [`src/matter/constructor_arity.rs`](types-constructor-arity.md)
- [`src/matter/constructor_of_wrong_type.rs`](types-constructor-of-wrong-type.md)
- [`src/matter/expected_function_type.rs`](types-expected-function-type.md)
- [`src/matter/implicit_not_determined.rs`](types-implicit-not-determined.md)
- [`src/matter/implicit_required.rs`](types-implicit-required.md)
- [`src/matter/internal.rs`](types-internal.md)
- [`src/matter/kernel_rejected.rs`](types-kernel-rejected.md)
- [`src/matter/matches.rs`](types-matches.md)
- [`src/matter/missing_cases.rs`](types-missing-cases.md)
- [`src/matter/names.rs`](types-names.md)
- [`src/matter/nested_recursion.rs`](types-nested-recursion.md)
- [`src/matter/not_a_signature.rs`](types-not-a-signature.md)
- [`src/matter/not_exact_split.rs`](types-not-exact-split.md)
- [`src/matter/not_yet_supported.rs`](types-not-yet-supported.md)
- [`src/matter/overlapping_clauses.rs`](types-overlapping-clauses.md)
- [`src/matter/parse.rs`](types-parse.md)
- [`src/matter/reason.rs`](types-reason.md)
- [`src/matter/scope.rs`](types-scope.md)
- [`src/matter/scrutinee_in_case.rs`](types-scrutinee-in-case.md)
- [`src/matter/type_mismatch.rs`](types-type-mismatch.md)
- [`src/matter/unreachable_clause.rs`](types-unreachable-clause.md)
