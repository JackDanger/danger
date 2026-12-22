// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ExpectedFunctionType`: a λ, or something applied to an argument, stands at a type that cannot take it, or that is not known yet.

use super::clauses::{BinderSort, Operator, Undetermined, dimension_names};
use super::matches::{HeadKind, Of};
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ExpectedFunctionType {
    /// Something is applied to an argument, and its type is not determined yet.
    AppliedAtAnOpenType = "applied-at-an-open-type" { undetermined: Box<Undetermined> },
    /// Something is applied to an argument, and its type is no function type and no extension type.
    AppliedAtNoFunctionType = "applied-at-no-function-type" {
        actual: ShownTerm,
        /// where that type takes no argument whatever comes, and the call's head has a name
        left_over: Option<LeftOver>,
        reason: Reason,
    },
    /// A clause writes patterns for some of the dimensions of an extension type in its function's signature, and not for all.
    ClauseBindsTooFewDimensions = "clause-binds-too-few-dimensions" {
        writes: usize,
        arity: usize,
        /// the signature from the first of those patterns on
        expected: ShownTerm,
        reason: Reason,
        /// of which match it is a refusal, where the compiler of matches finds it: in clauses that match
        in_the_match: Option<Box<Of>>,
    },
    /// An element of an extension type is applied to fewer dimensions than the type has.
    CubeAppliedToTooFewDimensions = "cube-applied-to-too-few-dimensions" {
        given: usize,
        arity: usize,
        actual: ShownTerm,
        reason: Reason,
    },
    /// A head's declared type has an implicit argument at a position where, after the arguments before it, the head's type is no function type.
    DeclaredImplicitAtNoFunctionType = "declared-implicit-at-no-function-type" {
        head: Box<NamedItem>,
        implicit: Box<NamedItem>,
        actual: ShownTerm,
        reason: Reason,
    },
    /// A dimension is applied to an argument.
    DimensionAppliedToAnArgument = "dimension-applied-to-an-argument",
    /// A λ is checked against a type that is not determined yet.
    LambdaAtAnOpenType = "lambda-at-an-open-type" { undetermined: Box<Undetermined> },
    /// At one of a λ's binders the type that it is checked against is no function type (at a named binder, no extension type either).
    LambdaAtNoFunctionType = "lambda-at-no-function-type" {
        at: AtBinder,
        /// how many of the λ's binders were bound before this one
        bound_already: usize,
        /// how many are left, this one among them
        left: usize,
        /// the type at this binder
        expected: ShownTerm,
        /// the type waits for a definition to unfold, as the reason says: it may have room yet
        waits: bool,
        reason: Reason,
    },
    /// A λ, with those directly nested in its body, binds fewer dimensions than the extension type that it is checked against has.
    LambdaBindsTooFewDimensions = "lambda-binds-too-few-dimensions" {
        binds: usize,
        arity: usize,
        expected: ShownTerm,
        reason: Reason,
    },
    /// `elim [ … ]`, which matches on the first explicit argument of the type that is expected, stands at a function type that after its implicit arguments has no argument, or one at which no
    /// constructor can be matched: a dimension, a cofibration, a hypothesis, or an argument whose type is no data type (the matches specification, 12.2).
    MatchGoalHasNoArgumentToMatchOn = "match-goal-has-no-argument-to-match-on" {
        of: Box<Of>,
        /// the type that is expected of the `elim`
        goal: ShownTerm,
        /// what it has where an argument to match on is wanted
        lacks: NoArgumentToMatchOn,
        /// Where a type is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty.
        reason: Reason,
    },
    /// `elim [ … ]`, which is a function, stands where the type that is expected is no function type (the matches specification, 12.2).
    MatchGoalIsNoFunction = "match-goal-is-no-function" {
        of: Box<Of>,
        /// the type that is expected of the `elim`
        goal: ShownTerm,
        /// the head form of that type
        head: HeadKind,
        /// Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty.
        reason: Reason,
    },
    /// A section leaves a place open where its operator's type takes no argument, or is not determined yet.
    OpenPlaceOfASectionTakesNoArgument = "open-place-of-a-section-takes-no-argument" {
        of: Operator,
        /// the operator's type at that place
        at: ShownTerm,
        /// that type is not determined yet
        open: bool,
        reason: Reason,
    },
    /// A section has fewer operand places left than the extension type that its operator has come to has dimensions.
    OperandsOfASectionShortOfACube = "operands-of-a-section-short-of-a-cube" {
        of: Operator,
        left: usize,
        arity: usize,
        actual: ShownTerm,
        reason: Reason,
    },
    /// A clause has a pattern where its function's signature is no function type.
    PatternAtNoFunctionType = "pattern-at-no-function-type" {
        /// the name that the pattern binds; none: antt went under a binder that the clause does not write
        pattern: Option<NamedItem>,
        /// the signature at the pattern
        expected: ShownTerm,
        reason: Reason,
        /// of which match it is a refusal, where the compiler of matches finds it: in clauses that match
        in_the_match: Option<Box<Of>>,
        /// there: how many explicit patterns each clause writes
        written: Option<u32>,
        /// there: how many explicit arguments the declared type has
        declared: Option<u32>,
    },
    /// A section has fewer places left open than the extension type that it is checked against has dimensions.
    SectionAtACubeOfMoreDimensions = "section-at-a-cube-of-more-dimensions" {
        open: usize,
        arity: usize,
        expected: ShownTerm,
        reason: Reason,
    },
    /// A constructor's section leaves more places open than the type that it is checked against binds arguments before its data type.
    SectionLeavesMoreOpenThanIsBound = "section-leaves-more-open-than-is-bound" {
        open: usize,
        expected: ShownTerm,
        binds: usize,
        reason: Reason,
    },
    /// A section leaves more places open than the type that it is checked against binds arguments.
    SectionOfMorePlacesThanAreBound = "section-of-more-places-than-are-bound" {
        open: usize,
        bound: usize,
        /// what the type is after those
        expected: ShownTerm,
        reason: Reason,
    },
}
}

shaped! {
/// A binder of a λ.
pub enum AtBinder {
    /// a name, or `_`
    Name { written: NamedItem },
    /// a tuple pattern
    TuplePattern,
    /// a record's pattern
    PatternOfARecord,
}
}

shaped! {
/// The explicit arguments that a call writes beyond what its head takes.
pub struct LeftOver {
    /// how many, the one that is refused among them
    pub arguments: usize,
    pub head: NamedItem,
}
}

shaped! {
/// What a function type has where an `elim [ … ]` wants an argument to match on.
pub enum NoArgumentToMatchOn {
    /// no explicit argument: what is left of the type after its implicit arguments, and that type's head form
    None { rest: ShownTerm, head: HeadKind },
    /// an argument of one of the three sorts that only a binder ranges over
    OfABinderSort { sort: BinderSort },
    /// an argument whose type is no data type
    AtNoDataType { ty: ShownTerm, head: HeadKind },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::AppliedAtAnOpenType { undetermined } => {
                to.words("this is applied to an argument but has a type not yet determined here");
                undetermined.which_it_is(to);
                undetermined.or_else(to);
                to.words("give the applied term a type (annotate its binder, `λ (f : …). …`, or bind it with a typed `let`)");
            }
            Finding::AppliedAtNoFunctionType {
                actual,
                left_over,
                reason,
            } => {
                to.words("this is applied to an argument but has type `")
                    .term(actual)
                    .words("`, which is not a function or extension (path) type");
                if let Some(LeftOver { arguments, head }) = left_over {
                    to.may_do(&[], false, |to| {
                        to.words(" — this call writes ").number(*arguments as u64);
                        to.words(match arguments {
                            1 => " explicit argument more than `",
                            _ => " explicit arguments more than `",
                        })
                        .name(head)
                        .words("` takes");
                    });
                }
                to.clause(reason);
            }
            Finding::DimensionAppliedToAnArgument => {
                to.words("this is a dimension, of type `𝕀`, and takes no argument: at a path type, a `λ` or a clause's pattern binds a dimension");
            }
            Finding::ClauseBindsTooFewDimensions {
                writes,
                arity,
                expected,
                reason,
                in_the_match,
            } => {
                // (the compiler of matches finds it of all the clauses at once, and stands at the function)
                let (who, from) = match in_the_match {
                    Some(_) => ("each clause writes ", "the first of them"),
                    None => ("this clause writes ", "this pattern"),
                };
                to.words(who)
                    .number(*writes as u64)
                    .words(" of the ")
                    .number(*arity as u64)
                    .words(" dimension patterns, but an extension type's elements bind all its dimensions at once; the signature from ")
                    .words(from)
                    .words(" on is the ")
                    .number(*arity as u64)
                    .words("-dimensional extension type `")
                    .term(expected)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words("write all ")
                    .number(*arity as u64)
                    .words(" dimension patterns, or none and bind the dimensions on the right (with two dimensions, `… = λ i j. …`)");
            }
            Finding::CubeAppliedToTooFewDimensions {
                given,
                arity,
                actual,
                reason,
            } => {
                to.words("this is applied to ")
                    .number(*given as u64)
                    .words(
                        " dimension(s), but there is no partially applied cube; its type is the ",
                    )
                    .number(*arity as u64)
                    .words("-dimensional extension type `")
                    .term(actual)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words("apply it to all ")
                    .number(*arity as u64)
                    .words(" of its dimensions at once (to use it partly applied, η-expand: `λ ");
                dimension_names(to, arity - given);
                to.words(". e r̄ ");
                dimension_names(to, arity - given);
                to.words("`, `r̄` standing for the ")
                    .number(*given as u64)
                    .words(" dimension argument(s) already written)");
            }
            Finding::DeclaredImplicitAtNoFunctionType {
                head,
                implicit,
                actual,
                reason,
            } => {
                to.words("`")
                    .name(head)
                    .words("`'s declared type has an implicit argument `")
                    .braced(implicit)
                    .words("` at this position, but after the arguments before it `")
                    .name(head)
                    .words("`'s type is `")
                    .term(actual)
                    .words("`, not a function type")
                    .clause(reason);
            }
            Finding::LambdaAtAnOpenType { undetermined } => {
                to.words("this λ is checked against a type not yet determined here");
                undetermined.which_it_is(to);
                undetermined.or_else(to);
                to.words("put the λ under a typed `let`");
            }
            Finding::LambdaAtNoFunctionType {
                at,
                bound_already,
                left,
                expected,
                waits,
                reason,
            } => {
                // (Both numbers are told where the type has run out.)
                match *bound_already > 0 && !waits {
                    true => {
                        to.words("this λ has ")
                            .number((bound_already + left) as u64)
                            .words(" binders, but its type has room for only ")
                            .number(*bound_already as u64)
                            .words(": at ");
                        match at {
                            AtBinder::Name { written } => to.words("`").name(written).words("`"),
                            AtBinder::TuplePattern => to.words("its tuple pattern"),
                            AtBinder::PatternOfARecord => to.words("its record's pattern"),
                        };
                        to.words(" the type is `");
                    }
                    false => {
                        to.words("this λ is checked against `");
                    }
                }
                to.term(expected)
                    .words(match at {
                        AtBinder::Name { .. } => {
                            "`, which is not a function or extension (path) type"
                        }
                        _ => "`, which is not a function type",
                    })
                    .clause(reason);
            }
            Finding::LambdaBindsTooFewDimensions {
                binds,
                arity,
                expected,
                reason,
            } => {
                to.words("this λ binds ")
                    .number(*binds as u64)
                    .words(" of the ")
                    .number(*arity as u64)
                    .words(" dimensions of the extension type `")
                    .term(expected)
                    .words("` it is checked against, whose elements abstract all ")
                    .number(*arity as u64)
                    .words(" at once")
                    .clause(reason)
                    .advice()
                    .words("bind all ")
                    .number(*arity as u64)
                    .words(" dimensions in this λ (η-expanding the body if it is a function of the remaining ones: `λ ");
                dimension_names(to, *arity);
                to.words(". e ");
                dimension_names(to, *arity);
                to.words("`)");
            }
            // (12.2: the form opens the leading implicit binders and matches on the first explicit one.)
            Finding::MatchGoalHasNoArgumentToMatchOn {
                goal,
                lacks,
                reason,
                ..
            } => {
                to.words("`elim [ … ]` matches on the first explicit argument of the type that is expected here, `")
                    .term(goal)
                    .words("`, ");
                match lacks {
                    NoArgumentToMatchOn::None { rest, head } => to
                        .words("which has none: after its implicit arguments it is `")
                        .term(rest)
                        .words("`, ")
                        .clause(head),
                    NoArgumentToMatchOn::OfABinderSort { sort } => to
                        .words("and that argument is ")
                        .words(match sort {
                            BinderSort::Interval => "a dimension",
                            BinderSort::Cofibrations => "a cofibration",
                            BinderSort::Proofs => "a hypothesis `[φ]`",
                        })
                        .words(", at which no constructor can be matched"),
                    NoArgumentToMatchOn::AtNoDataType { ty, head } => to
                        .words("and that argument's type, `")
                        .term(ty)
                        .words("`, is ")
                        .clause(head),
                };
                // (the type is only sealed: the clause says which definition to unfold, and antt tries that line)
                if !reason.0.is_empty() {
                    to.clause(reason);
                    return;
                }
                to.advice()
                    .words("to match on a value `e`, write `elim e [ … ]`");
            }
            Finding::MatchGoalIsNoFunction {
                goal, head, reason, ..
            } => {
                to.words("`elim [ … ]` is a function, and the type that is expected here, `")
                    .term(goal)
                    .words("`, is ")
                    .clause(head);
                // (the type is only sealed: the clause says which definition to unfold, and antt tries that line)
                if !reason.0.is_empty() {
                    to.clause(reason);
                    return;
                }
                to.advice()
                    .words("to match on a value `e`, write `elim e [ … ]`");
            }
            Finding::OpenPlaceOfASectionTakesNoArgument {
                of,
                at,
                open,
                reason,
            } => {
                to.words("this section of ")
                    .clause(of)
                    .words(" leaves an argument place open, but its type at that place, `")
                    .term(at)
                    .words(match open {
                        true => {
                            "`, is not yet determined, so the binder's type cannot be read off it"
                        }
                        false => "`, takes no argument",
                    })
                    .clause(reason);
            }
            Finding::OperandsOfASectionShortOfACube {
                of,
                left,
                arity,
                actual,
                reason,
            } => {
                to.words("this section of ")
                    .clause(of)
                    .words(" has ")
                    .number(*left as u64)
                    .words(" operand place(s) left where its type is a ")
                    .number(*arity as u64)
                    .words("-dimensional extension type (antt's docs/kernel/extension-types.md §2), which takes all ")
                    .number(*arity as u64)
                    .words(" dimensions at once: `")
                    .term(actual)
                    .words("`")
                    .clause(reason);
            }
            // (The compiler of matches finds it of all the clauses at once, and stands at the function: so it counts, and points at no one pattern.)
            Finding::PatternAtNoFunctionType {
                expected,
                reason,
                written: Some(written),
                declared: Some(declared),
                ..
            } => {
                let patterns = |n: u32| if n == 1 { " pattern" } else { " patterns" };
                to.words("the clauses write ")
                    .number(u64::from(*written))
                    .words(patterns(*written))
                    .words(", and the declared type has only ")
                    .number(u64::from(*declared))
                    .words(if *declared == 1 {
                        " explicit argument"
                    } else {
                        " explicit arguments"
                    })
                    .words(": after that it is `")
                    .term(expected)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words("write ")
                    .number(u64::from(*declared))
                    .words(patterns(*declared))
                    .words(" in each clause and bind the rest in the body by `λ`, or give the type more arguments");
            }
            Finding::PatternAtNoFunctionType {
                expected, reason, ..
            } => {
                to.words("this pattern needs a function (or path) type to bind, but the signature at this point is `")
                    .term(expected)
                    .words("`")
                    .clause(reason);
            }
            Finding::SectionAtACubeOfMoreDimensions {
                open,
                arity,
                expected,
                reason,
            } => {
                to.words("this section leaves ")
                    .number(*open as u64)
                    .words(" place(s) open, but it is checked against the ")
                    .number(*arity as u64)
                    .words("-dimensional extension type `")
                    .term(expected)
                    .words("`, which a λ enters by exactly ")
                    .number(*arity as u64)
                    .words(" dimension binders")
                    .clause(reason)
                    .advice()
                    .words("write a λ instead");
            }
            Finding::SectionLeavesMoreOpenThanIsBound {
                open,
                expected,
                binds,
                reason,
            } => {
                to.words("this section leaves ")
                    .number(*open as u64)
                    .words(" argument place(s) open, so it denotes a function of ")
                    .number(*open as u64)
                    .words(" argument(s), but the type it is checked against is `")
                    .term(expected)
                    .words("`, which binds ")
                    .number(*binds as u64)
                    .words(" argument(s) before the data type")
                    .clause(reason);
            }
            Finding::SectionOfMorePlacesThanAreBound {
                open,
                bound,
                expected,
                reason,
            } => {
                to.words("this section leaves ")
                    .number(*open as u64)
                    .words(" argument place(s) open, so it denotes a function of ")
                    .number(*open as u64)
                    .words(" argument(s), but the type it is checked against binds ")
                    .number(*bound as u64)
                    .words(" of them and is then `")
                    .term(expected)
                    .words("`, not a function or extension (path) type")
                    .clause(reason);
            }
        }
    }
}

impl Finding {
    /// Of which match it is a refusal, if it is one of the compiler of matches' ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchGoalHasNoArgumentToMatchOn { of, .. }
            | Finding::MatchGoalIsNoFunction { of, .. } => Some(of),
            Finding::ClauseBindsTooFewDimensions { in_the_match, .. }
            | Finding::PatternAtNoFunctionType { in_the_match, .. } => in_the_match.as_deref(),
            _ => None,
        }
    }
}
