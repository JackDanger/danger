// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The match compiler's refusals as findings (matches 18.2, 18.3).

use super::{Calls, ShownLevel, Sym};
use super::{Finding, Held, Holds, KernelKind, Kind as K, Matter, Meta, Place, Shown};
use crate::ids::{Con, Sort};
use crate::syntax::DeclId;
use antt_matches::judge::map::Taken;
use antt_matches::sem::Types;
use antt_matches::why::{EntryKind, Fault, Misfit, MutualWhy, StuckAt, Undesigned, Why};

/// The refusal with all that was in hand.
pub fn whole(it: Refused, at: Place) -> Finding {
    let (code, kind) = code_and_kind(&it.case.taken.why);
    let whole = Some(Whole(std::rc::Rc::new(it)));
    Finding::new(at, Matter::OfAMatch { kind, code, whole })
}

/// The compiler's data as a finding holds them. A binder is its level; a `PatVar` is the number of the tree's `Var`.
pub struct Handed;

impl Types for Handed {
    type V = Shown;
    type Cof = Shown;
    type Sort = Sort;
    type Con = Con;
    type Record = u32;
    type Field = Sym;
    type Meta = Meta;
    type At = Place;
    type Clo = ();
    type Lv = ShownLevel;
    type Tm = ();
    type Var = u32;
    type Limit = ();
    type Kernel = ();
}

/// One refusal of the compiler's, and a handle whose context is the one in which it was made.
pub struct Case {
    pub taken: Taken<Handed>,
    pub here: Shown,
    /// of a missing case: the binders at which an absurd split was admitted
    pub empty: Vec<u32>,
    pub calls: Option<Calls<Shown>>,
}

pub struct Refused {
    pub case: Case,
    /// the functions that are compiled together, with their types; none for an `elim`
    pub members: Vec<(DeclId, Shown)>,
    /// the place of the `elim`, or of the first function's name
    pub at: Place,
    /// a handle whose context is the one around the match
    pub outer: Shown,
    /// the level of the match's first own binder
    pub base: u32,
    /// under a written motive, the constructor whose cases are gone through
    pub cases_of: Option<Con>,
    /// where a call was being served: the number of the function that it calls
    pub serving: Option<u32>,
    /// all the missing cases, if they were sought
    pub missing: Vec<Case>,
    /// the search for them was broken off: how many more it had met
    pub unlisted: Option<u32>,
    /// the handles in all of this
    pub holds: Vec<Held>,
}

#[derive(Clone)]
pub struct Whole(pub std::rc::Rc<Refused>);

impl PartialEq for Whole {
    fn eq(&self, other: &Whole) -> bool {
        std::rc::Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Whole {}

impl std::fmt::Debug for Whole {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0.case.taken.why.name())
    }
}

impl Holds for Whole {
    fn each(&self, f: &mut dyn FnMut(Held)) {
        self.0.holds.iter().copied().for_each(f)
    }
}

pub fn code_and_kind<T: Types>(why: &Why<T>) -> (&'static str, K) {
    match why {
        Why::Arity { declared: None, .. } => (
            "match-clauses-differ-in-their-number-of-patterns",
            K::NotExactSplit,
        ),
        Why::Arity {
            declared: Some(_), ..
        } => ("pattern-at-no-function-type", K::ExpectedFunctionType),
        Why::TooFewDimensions { .. } => {
            ("clause-binds-too-few-dimensions", K::ExpectedFunctionType)
        }
        Why::NonLinear { .. } => ("match-name-bound-twice", K::Scope),
        Why::Scope { .. } => ("match-hypothesis-named-in-a-clause", K::Scope),
        Why::Overlap { .. } => ("match-overlap", K::OverlappingClauses),
        Why::CoversNothing { .. } => ("match-clause-covers-nothing", K::UnreachableClause),
        Why::NotExactSplit { .. } => ("match-not-exact-split", K::NotExactSplit),
        Why::WrongConstructor { .. } => ("match-wrong-constructor", K::ConstructorOfWrongType),
        Why::ConstructorOfTwoTypes { .. } => ("match-constructor-of-two-types", K::CannotInfer),
        Why::ConstructorArity { .. } => ("match-constructor-arity", K::ConstructorArity),
        Why::NoSuchField { .. } => ("match-no-such-implicit-field", K::ConstructorArity),
        Why::FieldNamedAgain { .. } => ("implicit-named-again", K::TypeMismatch),
        Why::NamedOutOfOrder { .. } => (
            "match-implicit-field-named-out-of-order",
            K::ConstructorArity,
        ),
        Why::Inaccessible { .. } => (
            "match-constructor-pattern-at-a-decided-value",
            K::TypeMismatch,
        ),
        Why::MissingCase { absurd: false, .. } => ("match-missing-case", K::MissingCases),
        Why::MissingCase { absurd: true, .. } => (
            "match-elim-with-no-cases-is-missing-a-case",
            K::MissingCases,
        ),
        Why::CaseLeftOut { .. } => (
            "match-no-case-for-a-constructor-under-a-written-motive",
            K::MissingCases,
        ),
        Why::Unreachable { .. } => ("match-unreachable-clause", K::UnreachableClause),
        Why::NotData { .. } => ("match-on-no-data-type", K::ExpectedDataType),
        Why::ExpectedRecord { labeled, .. } => match labeled {
            false => ("match-tuple-pattern-at-no-record", K::ExpectedRecord),
            true => ("match-records-pattern-at-no-record", K::ExpectedRecord),
        },
        Why::LabelsDoNotFit { misfit, .. } => match misfit {
            Misfit::Hidden(..) => ("pattern-of-a-record-with-private-fields", K::Scope),
            Misfit::NamesAHiddenOne(..) => ("private-field", K::Scope),
            Misfit::Twice(_) => ("field-twice-in-a-pattern", K::TypeMismatch),
            Misfit::NoSuchField(_) => ("has-no-field", K::TypeMismatch),
            Misfit::LeftOut(_) => ("pattern-of-a-record-leaves-out-a-field", K::TypeMismatch),
            Misfit::TakesImplicits(_) => ("pattern-binds-a-field-with-implicits", K::TypeMismatch),
        },
        Why::ArgumentOfACallAtNoRecord { .. } => (
            "match-argument-of-a-call-is-at-no-record-type",
            K::ExpectedRecord,
        ),
        Why::TupleArity { .. } => ("tuple-pattern-of-another-length", K::TypeMismatch),
        Why::GoalIsAPretype { .. } => ("match-goal-is-a-pretype", K::ExpectedType),
        Why::StaysOver { .. } => (
            "match-argument-at-a-pretype-depends-on-what-is-matched-on",
            K::IndexEquationNotSolved,
        ),
        Why::SplitInsideACube { .. } => ("match-split-inside-a-cube", K::NotYetSupported),
        Why::PatternAtAPretype { entry, .. } => match entry.kind {
            EntryKind::Cube => ("match-pattern-at-a-dimension", K::TypeMismatch),
            _ => ("match-pattern-at-a-pretype", K::Unsupported),
        },
        Why::NotDesigned { what, .. } => {
            let code = match what {
                Undesigned::Proof => "match-proof-among-the-arguments",
                Undesigned::BroughtInThatStays => {
                    "match-call-beside-a-dimension-or-an-argument-at-a-pretype"
                }
            };
            (code, K::NotYetSupported)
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
            (code, K::IndexEquationNotSolved)
        }
        Why::NotStructural { .. } => ("match-not-structural", K::NotStructural),
        Why::NoBelow { .. } => ("match-call-too-deep-for-its-type", K::NotStructural),
        Why::ParametersInTheReach { .. } => (
            "match-parameter-depends-on-what-the-recursion-generalizes",
            K::NotStructural,
        ),
        Why::ReachNotMovable { .. } => (
            "match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype",
            K::NotStructural,
        ),
        Why::IndexLeaf { .. } => (
            "match-index-of-the-recursion-is-neither-fixed-nor-a-variable",
            K::NotStructural,
        ),
        Why::CallHasNoHead { .. } => (
            "match-call-lacks-the-constructor-of-the-pattern",
            K::NotStructural,
        ),
        Why::CallDiffers { .. } => (
            "match-call-changes-an-argument-that-the-recursion-keeps",
            K::NotStructural,
        ),
        Why::CallsEquationFails { .. } => ("match-equation-of-a-call-fails", K::NotStructural),
        Why::NoRecursionVariable { .. } => (
            "match-mutual-function-has-no-argument-to-recurse-on",
            K::NotYetSupported,
        ),
        Why::NoChoiceServes { .. } => (
            "match-no-choice-of-arguments-serves-the-calls",
            K::NotStructural,
        ),
        Why::MutualBlock { which, .. } => match which {
            MutualWhy::Signature => (
                "match-mutual-functions-recurse-on-unrelated-types",
                K::NotYetSupported,
            ),
            MutualWhy::Parameters(..) => (
                "match-mutual-functions-differ-in-parameters",
                K::NotYetSupported,
            ),
            MutualWhy::LevelArguments => (
                "match-mutual-functions-differ-in-level-arguments",
                K::NotYetSupported,
            ),
            MutualWhy::ParameterKinds { .. } => (
                "match-mutual-functions-differ-in-the-kind-of-a-parameter",
                K::NotYetSupported,
            ),
            MutualWhy::Stays(_) => (
                "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype",
                K::NotYetSupported,
            ),
            MutualWhy::Universes { .. } => {
                ("mutual-functions-in-different-universes", K::TypeMismatch)
            }
        },
        Why::NoExpectedType => ("match-no-expected-type", K::CannotInfer),
        Why::GoalHasNoArgument { .. } => (
            "match-goal-has-no-argument-to-match-on",
            K::ExpectedFunctionType,
        ),
        Why::GoalIsNoFunction { .. } => ("match-goal-is-no-function", K::ExpectedFunctionType),
        Why::HypothesisOnANestedPattern { .. } => {
            ("match-hypothesis-on-a-nested-pattern", K::Scope)
        }
        Why::HypothesisOfNoRecursiveField { .. } => (
            "match-hypothesis-of-no-recursive-field",
            K::ConstructorArity,
        ),
        Why::HypothesisWhereNoMotiveIsWritten { .. } => (
            "match-hypothesis-where-no-motive-is-written",
            K::NotStructural,
        ),
        Why::HypothesisBlank { .. } => ("match-blank-of-a-hypothesis-undecided", K::CannotInfer),
        Why::ClauseNotConfirmed { .. } => (
            "match-clause-does-not-hold-by-computation",
            K::ClauseNotConfirmed,
        ),
        Why::FaceNotMet { .. } => ("match-face-not-met", K::BoundaryMismatch),
        Why::WaitsOn { .. } => ("match-needs-what-is-still-open", K::CannotInfer),
        Why::Limit { .. } => (
            "elaboration-met-a-limit",
            K::KernelRejected(KernelKind::ResourceLimit),
        ),
        Why::RestsOn { .. } => (
            "match-needs-derived-definitions-that-were-not-admitted",
            K::DependsOnUnadmitted,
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
            (code, K::Internal)
        }
        Why::RefusedOutside => ("match-refused-outside", K::Internal),
    }
}
