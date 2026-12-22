// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is noted of a refusal before anything is read back.

use super::*;
use antt_matches::why::Misfit;

/// The code (18.3, rule C) and the kind of each refusal, BEFORE anything is read back: what [`owned`] notes first (18.2), since a limit can end the reading. The finding that is made afterward
/// has both from its own declaration, and is held to these (a debug assertion in `owned`).
pub(super) fn code_and_kind(why: &Why<Kernel>) -> (&'static str, EK) {
    match why {
        Why::Arity { declared: None, .. } => (
            "match-clauses-differ-in-their-number-of-patterns",
            EK::NotExactSplit,
        ),
        // (the elaborator's own code and kind for that fact, of a clause whose patterns are all names)
        Why::Arity {
            declared: Some(_), ..
        } => ("pattern-at-no-function-type", EK::ExpectedFunctionType),
        // (the elaborator's own, again)
        Why::TooFewDimensions { .. } => {
            ("clause-binds-too-few-dimensions", EK::ExpectedFunctionType)
        }
        Why::NonLinear { .. } => ("match-name-bound-twice", EK::Scope),
        Why::Scope { .. } => ("match-hypothesis-named-in-a-clause", EK::Scope),
        Why::Overlap { .. } => ("match-overlap", EK::OverlappingClauses),
        Why::CoversNothing { .. } => ("match-clause-covers-nothing", EK::UnreachableClause),
        Why::NotExactSplit { .. } => ("match-not-exact-split", EK::NotExactSplit),
        Why::WrongConstructor { .. } => ("match-wrong-constructor", EK::ConstructorOfWrongType),
        Why::ConstructorOfTwoTypes { .. } => ("match-constructor-of-two-types", EK::CannotInfer),
        Why::ConstructorArity { .. } => ("match-constructor-arity", EK::ConstructorArity),
        Why::NoSuchField { .. } => ("match-no-such-implicit-field", EK::ConstructorArity),
        // (the elaborator's own, which it tells of a function's implicit)
        Why::FieldNamedAgain { .. } => ("implicit-named-again", EK::TypeMismatch),
        Why::NamedOutOfOrder { .. } => (
            "match-implicit-field-named-out-of-order",
            EK::ConstructorArity,
        ),
        Why::Inaccessible { .. } => (
            "match-constructor-pattern-at-a-decided-value",
            EK::TypeMismatch,
        ),
        Why::MissingCase { absurd: false, .. } => ("match-missing-case", EK::MissingCases),
        Why::MissingCase { absurd: true, .. } => (
            "match-elim-with-no-cases-is-missing-a-case",
            EK::MissingCases,
        ),
        Why::CaseLeftOut { .. } => (
            "match-no-case-for-a-constructor-under-a-written-motive",
            EK::MissingCases,
        ),
        Why::Unreachable { .. } => ("match-unreachable-clause", EK::UnreachableClause),
        Why::NotData { .. } => ("match-on-no-data-type", EK::ExpectedDataType),
        Why::ExpectedRecord { labeled, .. } => match labeled {
            false => ("match-tuple-pattern-at-no-record", EK::ExpectedRecord),
            true => ("match-records-pattern-at-no-record", EK::ExpectedRecord),
        },
        // (the elaborator's own, which it tells of a λ's and a `let`'s pattern)
        Why::LabelsDoNotFit { misfit, .. } => match misfit {
            Misfit::Hidden(..) => ("pattern-of-a-record-with-private-fields", EK::Scope),
            Misfit::NamesAHiddenOne(..) => ("private-field", EK::Scope),
            Misfit::Twice(_) => ("field-twice-in-a-pattern", EK::TypeMismatch),
            Misfit::NoSuchField(_) => ("has-no-field", EK::TypeMismatch),
            Misfit::LeftOut(_) => ("pattern-of-a-record-leaves-out-a-field", EK::TypeMismatch),
            Misfit::TakesImplicits(_) => ("pattern-binds-a-field-with-implicits", EK::TypeMismatch),
        },
        Why::ArgumentOfACallAtNoRecord { .. } => (
            "match-argument-of-a-call-is-at-no-record-type",
            EK::ExpectedRecord,
        ),
        // (the elaborator's own, which it tells of a λ's and a `let`'s pattern)
        Why::TupleArity { .. } => ("tuple-pattern-of-another-length", EK::TypeMismatch),
        Why::GoalIsAPretype { .. } => ("match-goal-is-a-pretype", EK::ExpectedType),
        Why::StaysOver { .. } => (
            "match-argument-at-a-pretype-depends-on-what-is-matched-on",
            EK::IndexEquationNotSolved,
        ),
        Why::SplitInsideACube { .. } => ("match-split-inside-a-cube", EK::NotYetSupported),
        Why::PatternAtAPretype { entry, .. } => match entry.kind {
            EntryKind::Cube => ("match-pattern-at-a-dimension", EK::TypeMismatch),
            _ => ("match-pattern-at-a-pretype", EK::Unsupported),
        },
        Why::NotDesigned { what, .. } => {
            let code = match what {
                Undesigned::Proof => "match-proof-among-the-arguments",
                Undesigned::BroughtInThatStays => {
                    "match-call-beside-a-dimension-or-an-argument-at-a-pretype"
                }
            };
            (code, EK::NotYetSupported)
        }
        Why::Stuck(stuck) => {
            let code = match &stuck.at {
                StuckAt::Stays { .. } => {
                    "match-equation-changes-the-type-of-an-argument-at-a-pretype"
                }
                StuckAt::Field { near: Some(_), .. }
                | StuckAt::BinderCrossing { near: Some(_), .. } => {
                    "match-equation-sides-are-the-same"
                }
                StuckAt::Field { .. } => "match-equation-solves-a-field-by-what-stands-after-it",
                StuckAt::LeftOut { .. } => {
                    "match-solving-an-equation-leaves-behind-what-depends-on-it"
                }
                StuckAt::CrossesACube { .. } => {
                    "match-equation-solves-across-a-dimension-with-faces"
                }
                StuckAt::BinderType { .. } => "match-type-of-an-equation-depends-on-what-it-solves",
                StuckAt::BinderCrossing { .. } => {
                    "match-equation-solves-a-variable-by-what-stands-after-it"
                }
                StuckAt::ASideMayBecomeAVariable { .. } => {
                    "match-side-of-an-equation-at-a-record-type-may-become-a-variable"
                }
                StuckAt::NoStep { .. } => "match-no-step-solves-the-equation",
            };
            (code, EK::IndexEquationNotSolved)
        }
        Why::NotStructural { .. } => ("match-not-structural", EK::NotStructural),
        Why::NoBelow { .. } => ("match-call-too-deep-for-its-type", EK::NotStructural),
        Why::ParametersInTheReach { .. } => (
            "match-parameter-depends-on-what-the-recursion-generalizes",
            EK::NotStructural,
        ),
        Why::ReachNotMovable { .. } => (
            "match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype",
            EK::NotStructural,
        ),
        Why::IndexLeaf { .. } => (
            "match-index-of-the-recursion-is-neither-fixed-nor-a-variable",
            EK::NotStructural,
        ),
        Why::CallHasNoHead { .. } => (
            "match-call-lacks-the-constructor-of-the-pattern",
            EK::NotStructural,
        ),
        Why::CallDiffers { .. } => (
            "match-call-changes-an-argument-that-the-recursion-keeps",
            EK::NotStructural,
        ),
        Why::CallsEquationFails { .. } => ("match-equation-of-a-call-fails", EK::NotStructural),
        Why::NoRecursionVariable { .. } => (
            "match-mutual-function-has-no-argument-to-recurse-on",
            EK::NotYetSupported,
        ),
        Why::NoChoiceServes { .. } => (
            "match-no-choice-of-arguments-serves-the-calls",
            EK::NotStructural,
        ),
        Why::MutualBlock { which, .. } => match which {
            MutualWhy::Signature => (
                "match-mutual-functions-recurse-on-unrelated-types",
                EK::NotYetSupported,
            ),
            MutualWhy::Parameters(..) => (
                "match-mutual-functions-differ-in-parameters",
                EK::NotYetSupported,
            ),
            MutualWhy::LevelArguments => (
                "match-mutual-functions-differ-in-level-arguments",
                EK::NotYetSupported,
            ),
            MutualWhy::ParameterKinds { .. } => (
                "match-mutual-functions-differ-in-the-kind-of-a-parameter",
                EK::NotYetSupported,
            ),
            MutualWhy::Stays(_) => (
                "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype",
                EK::NotYetSupported,
            ),
            // (a code that stood before this compiler, with its kind)
            MutualWhy::Universes { .. } => {
                ("mutual-functions-in-different-universes", EK::TypeMismatch)
            }
        },
        Why::NoExpectedType => ("match-no-expected-type", EK::CannotInfer),
        Why::GoalHasNoArgument { .. } => (
            "match-goal-has-no-argument-to-match-on",
            EK::ExpectedFunctionType,
        ),
        Why::GoalIsNoFunction { .. } => ("match-goal-is-no-function", EK::ExpectedFunctionType),
        Why::HypothesisOnANestedPattern { .. } => {
            ("match-hypothesis-on-a-nested-pattern", EK::Scope)
        }
        Why::HypothesisOfNoRecursiveField { .. } => (
            "match-hypothesis-of-no-recursive-field",
            EK::ConstructorArity,
        ),
        Why::HypothesisWhereNoMotiveIsWritten { .. } => (
            "match-hypothesis-where-no-motive-is-written",
            EK::NotStructural,
        ),
        Why::HypothesisBlank { .. } => ("match-blank-of-a-hypothesis-undecided", EK::CannotInfer),
        Why::ClauseNotConfirmed { .. } => (
            "match-clause-does-not-hold-by-computation",
            EK::ClauseNotConfirmed,
        ),
        Why::FaceNotMet { .. } => ("match-face-not-met", EK::BoundaryMismatch),
        Why::WaitsOn { .. } => ("match-needs-what-is-still-open", EK::CannotInfer),
        // (it cannot be made: `Kernel`'s `Types::Limit` has no value)
        Why::Limit { limit, .. } => match *limit {},
        Why::RestsOn { .. } => (
            "match-needs-derived-definitions-that-were-not-admitted",
            EK::DependsOnUnadmitted,
        ),
        Why::Internal(fault) => {
            let code = match fault {
                Fault::KernelRefused { .. } => "match-internal-rejected-by-the-kernel",
                Fault::StateBroken { .. } => "match-internal-state-breaks-an-invariant",
                Fault::NoWitness { .. } => "match-internal-no-witness-found",
                Fault::WitnessNames { .. } => "match-internal-witness-names-what-it-avoids",
                Fault::WitnessDiffers(_) => "match-internal-witness-differs-from-its-value",
                Fault::IllTypedToAJudgment { .. } => "match-internal-value-ill-typed-at-a-judgment",
                Fault::DerivedLacks { .. } => "match-internal-derived-definition-wanting",
                Fault::WalkAndTreeDiffer { .. } => {
                    "match-internal-statement-and-tree-differ-on-a-case"
                }
                Fault::LeafDiffers { .. } => {
                    "match-internal-statement-and-term-differ-at-a-clauses-body"
                }
                Fault::NothingStopped => "match-internal-first-stop-asked-for-with-none",
            };
            (code, EK::Internal)
        }
        Why::RefusedOutside => ("match-refused-outside", EK::Internal),
    }
}

/// The place that the crate's refusal holds beside its span, where the two are one by the crate's own making: the pattern, or the split. The finding has no field for it: the span at which the crate
/// tells the refusal says it, once (the matches specification, 18.2). [`owned`] holds the two together by a debug assertion, so that a maker which gives another place shows itself. (An equation's
/// refusal is then MOVED, from the split to the pattern of the case's own constructor: `Judge::pattern_of_the_case`. The split, which is the first clause's pattern there, is told nowhere: it says
/// nothing of the case.)
pub(super) fn the_place_that_the_span_says(why: &Why<Kernel>) -> Option<Span> {
    match why {
        Why::Scope { place, .. }
        | Why::WrongConstructor { place, .. }
        | Why::ConstructorOfTwoTypes { place, .. }
        | Why::ConstructorArity { place, .. }
        | Why::NoSuchField { place, .. }
        | Why::FieldNamedAgain { place, .. }
        | Why::NamedOutOfOrder { place, .. } => Some(*place),
        Why::NotData { pattern, .. }
        | Why::ExpectedRecord { pattern, .. }
        | Why::LabelsDoNotFit { pattern, .. }
        | Why::TupleArity { pattern, .. }
        | Why::Inaccessible { pattern, .. }
        | Why::PatternAtAPretype { pattern, .. } => Some(*pattern),
        Why::Stuck(stuck) => Some(stuck.split),
        _ => None,
    }
}
