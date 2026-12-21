// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tree, and what a pattern may be (the matches specification, sections 4, 5, 8, 12 and 13): samples of their refusals.

use super::{
    Advice, Sample, Terms, asked, at, clause, con, declared, name, of_an_elim, of_f, place, quoted,
    sample, skeleton, var,
};
use super::{held_to_the_form, pinned};
use crate::matter::matches::{
    Derived, Form, HeadKind, Missing, Of, PatPlace, PatStep, Premise, Rule, Skeleton,
    SkeletonHolds, SkeletonPlace, WrittenAs,
};
use crate::matter::reason::{self, Reason};
use crate::matter::type_mismatch::Finding as Mismatch;
use crate::matter::{
    NamedItem, cannot_infer, clause_not_confirmed, constructor_arity, constructor_of_wrong_type,
    depends_on_unadmitted, expected_data_type, expected_function_type, expected_record,
    expected_type, missing_cases, not_exact_split, overlapping_clauses, scope, unreachable_clause,
};

pub(super) fn samples(s: &Terms) -> Vec<Sample> {
    use Advice::{Bears, None as NoAdvice};
    // every form of a place: an implicit one that is left out, an implicit one that is written, a nested constructor, a tuple, a dimension, what the equations decided
    let every_place = skeleton(
        Some("f"),
        6,
        vec![
            SkeletonPlace {
                implicit: Some(name("A")),
                holds: SkeletonHolds::Variable { name: None },
            },
            SkeletonPlace {
                implicit: Some(name("n")),
                holds: SkeletonHolds::Con {
                    constructor: declared("suc"),
                    parts: 1,
                    operator: false,
                },
            },
            var("m"),
            con("cons", 2),
            var("x"),
            con("cons", 2),
            var("y"),
            var("ys"),
            at(SkeletonHolds::Tuple { parts: 2 }),
            var("p"),
            var("q"),
            at(SkeletonHolds::Dimension {
                name: Some(name("i")),
            }),
            at(SkeletonHolds::Decided { value: s.t("g a") }),
        ],
    );
    let of_every_place = || {
        Box::new(Of {
            label: every_place.clone(),
            written_as: Form::Clauses,
        })
    };
    vec![
        sample(
            "the clauses differ",
            Bears,
            not_exact_split::Finding::MatchClausesDifferInTheirNumberOfPatterns {
                of: of_f(),
                clauses: vec![
                    not_exact_split::Writes {
                        clause: clause(1),
                        patterns: 1,
                    },
                    not_exact_split::Writes {
                        clause: clause(2),
                        patterns: 2,
                    },
                ],
            },
        ),
        sample(
            "the declared type is too short",
            Bears,
            expected_function_type::Finding::PatternAtNoFunctionType {
                pattern: None,
                expected: s.t("ℕ"),
                reason: Reason(Vec::new()),
                in_the_match: Some(of_f()),
                written: Some(3),
                declared: Some(2),
            },
        ),
        sample(
            "the declared type is too short, and what is left of it is only sealed",
            Bears,
            expected_function_type::Finding::PatternAtNoFunctionType {
                pattern: None,
                expected: s.t("ℕ"),
                reason: Reason(vec![reason::Clause::WaitsOn {
                    of: reason::Waits::AType,
                    definition: declared("Nat"),
                    remedy: reason::Remedy::Unfold { in_a_body: true },
                    a_trial_unfolds_it: true,
                }]),
                in_the_match: Some(of_f()),
                written: Some(3),
                declared: Some(2),
            },
        ),
        sample(
            "the declared type has one argument",
            Bears,
            expected_function_type::Finding::PatternAtNoFunctionType {
                pattern: None,
                expected: s.t("ℕ"),
                reason: Reason(Vec::new()),
                in_the_match: Some(of_f()),
                written: Some(2),
                declared: Some(1),
            },
        ),
        sample(
            "some of a square's dimensions",
            Bears,
            expected_function_type::Finding::ClauseBindsTooFewDimensions {
                writes: 1,
                arity: 2,
                expected: s.t("ℕ → ℕ"),
                reason: Reason(Vec::new()),
                in_the_match: Some(of_f()),
            },
        ),
        sample(
            "within an argument's pattern",
            Bears,
            not_exact_split::Finding::MatchNotExactSplit {
                of: of_f(),
                place: Box::new(PatPlace {
                    argument: 1,
                    path: vec![
                        PatStep::Tuple { component: 1 },
                        PatStep::Con {
                            constructor: declared("cons"),
                            field: 3,
                            written: WrittenAs::Nth { nth: 2 },
                        },
                    ],
                }),
                with_a_constructor: vec![clause(1)],
                with_a_variable: Vec::new(),
                with_a_tuple: vec![clause(2)],
            },
        ),
        sample(
            "at an implicit field",
            Bears,
            not_exact_split::Finding::MatchNotExactSplit {
                of: of_f(),
                place: Box::new(PatPlace {
                    argument: 2,
                    path: vec![PatStep::Con {
                        constructor: declared("cons"),
                        field: 1,
                        written: WrittenAs::Named { name: name("n") },
                    }],
                }),
                with_a_constructor: vec![clause(1)],
                with_a_variable: Vec::new(),
                with_a_tuple: vec![clause(2)],
            },
        ),
        sample(
            "a constructor in one clause and a tuple pattern in another",
            Bears,
            not_exact_split::Finding::MatchNotExactSplit {
                of: of_f(),
                place: Box::new(PatPlace {
                    argument: 1,
                    path: Vec::new(),
                }),
                with_a_constructor: vec![clause(1)],
                with_a_variable: vec![clause(3)],
                with_a_tuple: vec![clause(2)],
            },
        ),
        sample(
            "several clauses and one",
            Bears,
            not_exact_split::Finding::MatchNotExactSplit {
                of: of_f(),
                place: Box::new(PatPlace {
                    argument: 1,
                    path: Vec::new(),
                }),
                with_a_constructor: vec![clause(1), clause(3)],
                with_a_variable: Vec::new(),
                with_a_tuple: vec![clause(2)],
            },
        ),
        sample(
            "",
            Bears,
            scope::Finding::MatchNameBoundTwice {
                of: of_f(),
                variable: Box::new(name("x")),
                places: vec![place(), place()],
            },
        ),
        sample(
            "",
            Bears,
            scope::Finding::MatchHypothesisNamedInAClause {
                of: of_f(),
                named: Some(Box::new(name("h"))),
            },
        ),
        sample(
            "",
            Bears,
            scope::Finding::MatchHypothesisOnANestedPattern {
                of: of_an_elim(),
                named: Box::new(name("h")),
                pattern: place(),
            },
        ),
        sample(
            "a label with every form of a place",
            Bears,
            overlapping_clauses::Finding::MatchOverlap {
                of: of_every_place(),
                clauses: vec![clause(2), clause(3)],
                meant: None,
            },
        ),
        sample(
            "the cases of an elim expression",
            Bears,
            overlapping_clauses::Finding::MatchOverlap {
                of: of_an_elim(),
                clauses: vec![clause(1), clause(2)],
                meant: None,
            },
        ),
        sample(
            "a name that may be meant for a constructor",
            Bears,
            overlapping_clauses::Finding::MatchOverlap {
                of: of_f(),
                clauses: vec![clause(1), clause(2)],
                meant: Some(Box::new(overlapping_clauses::Meant {
                    variable: name("zero"),
                    constructor: name("ℕ.zero"),
                })),
            },
        ),
        sample(
            "a clause",
            Bears,
            unreachable_clause::Finding::MatchClauseCoversNothing {
                of: of_f(),
                clause: Box::new(clause(3)),
            },
        ),
        sample(
            "a case of an elim expression",
            Bears,
            unreachable_clause::Finding::MatchClauseCoversNothing {
                of: of_an_elim(),
                clause: Box::new(clause(3)),
            },
        ),
        sample(
            "no candidate: the name's data type was not admitted",
            Bears,
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
                of: of_f(),
                candidates: Vec::new(),
                data_type: Box::new(declared("ℕ")),
                constructors: vec![declared("zero"), declared("suc")],
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                    matched_at: s.t("ℕ"),
                    quoted: false,
                    belong_to: Vec::new(),
                    spelled_alike: false,
                    reason: Reason(Vec::new()),
                }),
            },
        ),
        sample(
            "one candidate",
            Bears,
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
                of: of_f(),
                candidates: vec![declared("true")],
                data_type: Box::new(declared("ℕ")),
                constructors: vec![declared("zero"), declared("suc")],
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                    matched_at: s.t("ℕ"),
                    quoted: false,
                    belong_to: vec![declared("Bool")],
                    spelled_alike: false,
                    reason: Reason(Vec::new()),
                }),
            },
        ),
        sample(
            "several candidates; more constructors than are told",
            Bears,
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
                of: of_f(),
                candidates: vec![declared("A.c"), declared("B.c")],
                data_type: Box::new(declared("D")),
                constructors: (1..=10).map(|k| declared(&format!("c{k}"))).collect(),
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                    matched_at: s.t("T b"),
                    quoted: true,
                    belong_to: vec![declared("A"), declared("B")],
                    spelled_alike: false,
                    reason: Reason(Vec::new()),
                }),
            },
        ),
        sample(
            "it belongs to another data type that is spelled alike",
            Bears,
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
                of: of_f(),
                candidates: vec![declared("yes")],
                data_type: Box::new(declared("Dec")),
                constructors: vec![declared("yes"), declared("no")],
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                    matched_at: s.t("T b"),
                    quoted: true,
                    belong_to: vec![declared("Dec")],
                    spelled_alike: true,
                    reason: Reason(Vec::new()),
                }),
            },
        ),
        sample(
            "the quoted type names a variable that the text writes further out, and a nearer binder hides",
            Bears,
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
                of: of_f(),
                candidates: vec![declared("true")],
                data_type: Box::new(declared("T")),
                constructors: vec![declared("c")],
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                    matched_at: s.t("T b"),
                    quoted: true,
                    belong_to: vec![declared("Bool")],
                    spelled_alike: false,
                    reason: Reason(vec![reason::Clause::NotInScope {
                        variables: vec![reason::Unnamed::WrittenElsewhere {
                            shown_as: name("b'"),
                            written: name("b"),
                            hidden_by_a_nearer: true,
                        }],
                    }]),
                }),
            },
        ),
        sample(
            "the quoted type names a variable that the text writes elsewhere; no nearer binder was found (a value made by hand: no text is known)",
            Bears,
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
                of: of_f(),
                candidates: vec![declared("true")],
                data_type: Box::new(declared("T")),
                constructors: vec![declared("c")],
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                    matched_at: s.t("T b"),
                    quoted: true,
                    belong_to: vec![declared("Bool")],
                    spelled_alike: false,
                    reason: Reason(vec![reason::Clause::NotInScope {
                        variables: vec![reason::Unnamed::WrittenElsewhere {
                            shown_as: name("b'"),
                            written: name("b"),
                            hidden_by_a_nearer: false,
                        }],
                    }]),
                }),
            },
        ),
        sample(
            "a type with no constructor",
            Bears,
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
                of: of_f(),
                candidates: vec![declared("true")],
                data_type: Box::new(declared("Empty")),
                constructors: Vec::new(),
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                    matched_at: s.t("ℕ"),
                    quoted: false,
                    belong_to: vec![declared("Bool")],
                    spelled_alike: false,
                    reason: Reason(Vec::new()),
                }),
            },
        ),
        sample(
            "",
            Bears,
            cannot_infer::Finding::MatchConstructorOfTwoTypes {
                of: of_an_elim(),
                constructors: vec![declared("Forest.nil"), declared("Tree.leaf")],
                data_types: vec![declared("Forest"), declared("Tree")],
            },
        ),
        sample(
            "no field",
            Bears,
            constructor_arity::Finding::MatchConstructorArity {
                of: of_f(),
                constructor: Box::new(declared("zero")),
                written: 1,
                fields: 0,
                dimensions: 0,
            },
        ),
        sample(
            "one field",
            Bears,
            constructor_arity::Finding::MatchConstructorArity {
                of: of_f(),
                constructor: Box::new(declared("suc")),
                written: 2,
                fields: 1,
                dimensions: 0,
            },
        ),
        sample(
            "several fields",
            Bears,
            constructor_arity::Finding::MatchConstructorArity {
                of: of_f(),
                constructor: Box::new(declared("cons")),
                written: 1,
                fields: 2,
                dimensions: 0,
            },
        ),
        sample(
            "a path constructor: fields and dimensions",
            Bears,
            constructor_arity::Finding::MatchConstructorArity {
                of: of_f(),
                constructor: Box::new(declared("squash")),
                written: 2,
                fields: 2,
                dimensions: 1,
            },
        ),
        sample(
            "it has implicit fields",
            Bears,
            constructor_arity::Finding::MatchNoSuchImplicitField {
                of: of_f(),
                constructor: Box::new(declared("cons")),
                name: quoted("z"),
                name_at: place(),
                implicit_fields: vec![name("A"), name("n")],
            },
        ),
        sample(
            "it has none",
            Bears,
            constructor_arity::Finding::MatchNoSuchImplicitField {
                of: of_f(),
                constructor: Box::new(declared("suc")),
                name: quoted("z"),
                name_at: place(),
                implicit_fields: Vec::new(),
            },
        ),
        sample(
            "an implicit field of a constructor is named again",
            NoAdvice,
            Mismatch::ImplicitNamedAgain {
                implicit: name("n"),
                of: declared("cons"),
                before_the_next_explicit: false,
                in_the_match: Some(of_f()),
            },
        ),
        sample(
            "too late",
            Bears,
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
                of: of_f(),
                constructor: Box::new(declared("cons")),
                name: quoted("n"),
                name_at: place(),
                stands: constructor_arity::OutOfOrder::TooLate,
            },
        ),
        sample(
            "too early",
            Bears,
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
                of: of_f(),
                constructor: Box::new(declared("cons")),
                name: quoted("n"),
                name_at: place(),
                stands: constructor_arity::OutOfOrder::TooEarly,
            },
        ),
        sample(
            "an instance field",
            Bears,
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
                of: of_f(),
                constructor: Box::new(declared("cons")),
                name: quoted("-o"),
                name_at: place(),
                stands: constructor_arity::OutOfOrder::InstanceTooEarly,
            },
        ),
        sample(
            "a brace is kept from a dash at the name's beginning",
            Bears,
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
                of: of_f(),
                constructor: Box::new(declared("cons")),
                name: quoted("-n"),
                name_at: place(),
                stands: constructor_arity::OutOfOrder::TooLate,
            },
        ),
        sample(
            "and at its end",
            Bears,
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
                of: of_f(),
                constructor: Box::new(declared("cons")),
                name: quoted("n-"),
                name_at: place(),
                stands: constructor_arity::OutOfOrder::TooLate,
            },
        ),
        sample(
            "and from a `!` at its beginning",
            Bears,
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
                of: of_f(),
                constructor: Box::new(declared("cons")),
                name: quoted("!n"),
                name_at: place(),
                stands: constructor_arity::OutOfOrder::TooEarly,
            },
        ),
        sample(
            "and at its end",
            Bears,
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
                of: of_f(),
                constructor: Box::new(declared("cons")),
                name: quoted("n!"),
                name_at: place(),
                stands: constructor_arity::OutOfOrder::TooEarly,
            },
        ),
        sample(
            "",
            Bears,
            constructor_arity::Finding::MatchHypothesisOfNoRecursiveField {
                of: of_an_elim(),
                named: Box::new(name("h")),
                field: s.boxed("x"),
            },
        ),
        sample(
            "by clauses",
            Bears,
            missing_cases::Finding::MatchMissingCase {
                of: of_f(),
                state: vec![s.entry("a"), s.entry("n")],
                cases: Vec::new(),
            },
        ),
        sample(
            "by clauses: an operator, an operator's constructor in its hole and as an argument, a name that is a part of an operator's",
            Bears,
            missing_cases::Finding::MatchMissingCase {
                of: Box::new(Of {
                    label: Skeleton {
                        head: Some(declared("◌≤?◌")),
                        operator: true,
                        arguments: 2,
                        places: vec![
                            at(SkeletonHolds::Con {
                                constructor: declared("◌∷◌"),
                                parts: 2,
                                operator: true,
                            }),
                            var("x"),
                            con("suc", 1),
                            at(SkeletonHolds::Con {
                                constructor: declared("◌∷◌"),
                                parts: 2,
                                operator: true,
                            }),
                            var("y"),
                            var("ys"),
                            con("(x)", 1),
                            at(SkeletonHolds::Variable { name: None }),
                        ],
                    },
                    written_as: Form::Clauses,
                }),
                state: Vec::new(),
                cases: Vec::new(),
            },
        ),
        sample(
            "by clauses: an implicit argument whose name begins with a dash, so that an operator stands by prefix",
            Bears,
            missing_cases::Finding::MatchMissingCase {
                of: Box::new(Of {
                    label: Skeleton {
                        head: Some(declared("◌+◌")),
                        operator: true,
                        arguments: 3,
                        places: vec![
                            SkeletonPlace {
                                implicit: Some(name("-n")),
                                holds: SkeletonHolds::Con {
                                    constructor: declared("suc"),
                                    parts: 1,
                                    operator: false,
                                },
                            },
                            at(SkeletonHolds::Variable { name: None }),
                            var("a"),
                            var("b"),
                        ],
                    },
                    written_as: Form::Clauses,
                }),
                state: Vec::new(),
                cases: Vec::new(),
            },
        ),
        sample(
            "by clauses, sought: an argument's type is empty there",
            Bears,
            missing_cases::Finding::MatchMissingCase {
                of: of_f(),
                state: Vec::new(),
                cases: vec![Missing {
                    case: of_f().label,
                    empty: Some(name("a")),
                    split: None,
                }],
            },
        ),
        sample(
            "by clauses, sought: no argument's type is",
            Bears,
            missing_cases::Finding::MatchMissingCase {
                of: of_f(),
                state: Vec::new(),
                cases: vec![Missing {
                    case: of_f().label,
                    empty: None,
                    split: None,
                }],
            },
        ),
        sample(
            "by clauses, sought: the file cannot write the case's constructor",
            Bears,
            missing_cases::Finding::MatchMissingCase {
                of: of_f(),
                state: Vec::new(),
                cases: vec![Missing {
                    case: skeleton(
                        Some("f"),
                        1,
                        vec![at(SkeletonHolds::Con {
                            constructor: NamedItem::made(
                                Some("home.A.v1"),
                                None,
                                "‹out of reach home.A.v1›".to_string(),
                                true,
                            ),
                            parts: 0,
                            operator: false,
                        })],
                    ),
                    empty: None,
                    split: None,
                }],
            },
        ),
        sample(
            "by clauses, sought: several cases",
            Bears,
            missing_cases::Finding::MatchMissingCase {
                of: of_f(),
                state: Vec::new(),
                cases: vec![
                    Missing {
                        case: of_f().label,
                        empty: Some(name("a")),
                        split: None,
                    },
                    Missing {
                        case: skeleton(Some("f"), 2, vec![var("a"), con("zero", 0)]),
                        empty: None,
                        split: None,
                    },
                ],
            },
        ),
        sample(
            "in an elim expression, sought: several cases",
            Bears,
            missing_cases::Finding::MatchMissingCase {
                of: of_an_elim(),
                state: Vec::new(),
                cases: vec![
                    Missing {
                        case: of_an_elim().label,
                        empty: None,
                        split: None,
                    },
                    Missing {
                        case: skeleton(None, 1, vec![con("zero", 0)]),
                        empty: None,
                        split: None,
                    },
                ],
            },
        ),
        sample(
            "by clauses, at an absurd clause",
            Bears,
            missing_cases::Finding::MatchElimWithNoCasesIsMissingACase {
                of: of_f(),
                state: Vec::new(),
                cases: Vec::new(),
            },
        ),
        sample(
            "by clauses, at an absurd clause, sought: several constructors fit",
            Bears,
            missing_cases::Finding::MatchElimWithNoCasesIsMissingACase {
                of: of_f(),
                state: Vec::new(),
                cases: vec![
                    Missing {
                        case: of_f().label,
                        empty: None,
                        split: None,
                    },
                    Missing {
                        case: skeleton(Some("f"), 2, vec![var("a"), con("zero", 0)]),
                        empty: None,
                        split: None,
                    },
                ],
            },
        ),
        sample(
            "in an elim expression with no case, sought: one constructor fits",
            Bears,
            missing_cases::Finding::MatchElimWithNoCasesIsMissingACase {
                of: of_an_elim(),
                state: Vec::new(),
                cases: vec![Missing {
                    case: of_an_elim().label,
                    empty: None,
                    split: None,
                }],
            },
        ),
        sample(
            "in an elim expression",
            Bears,
            missing_cases::Finding::MatchMissingCase {
                of: of_an_elim(),
                state: Vec::new(),
                cases: Vec::new(),
            },
        ),
        sample(
            "in an elim expression with no case",
            Bears,
            missing_cases::Finding::MatchElimWithNoCasesIsMissingACase {
                of: of_an_elim(),
                state: Vec::new(),
                cases: Vec::new(),
            },
        ),
        sample(
            "",
            Bears,
            missing_cases::Finding::MatchNoCaseForAConstructorUnderAWrittenMotive {
                of: of_an_elim(),
                data_type: Box::new(declared("ℕ")),
                left_out: vec![
                    missing_cases::LeftOut {
                        constructor: declared("zero"),
                        case: skeleton(None, 1, vec![con("zero", 0)]),
                    },
                    missing_cases::LeftOut {
                        constructor: declared("suc"),
                        case: of_an_elim().label,
                    },
                ],
                of_its_block: false,
            },
        ),
        sample(
            "one case",
            Bears,
            missing_cases::Finding::MatchNoCaseForAConstructorUnderAWrittenMotive {
                of: of_an_elim(),
                data_type: Box::new(declared("ℕ")),
                left_out: vec![missing_cases::LeftOut {
                    constructor: declared("suc"),
                    case: skeleton(
                        None,
                        1,
                        vec![con("suc", 1), at(SkeletonHolds::Variable { name: None })],
                    ),
                }],
                of_its_block: false,
            },
        ),
        sample(
            "a constructor of another type of the block",
            Bears,
            missing_cases::Finding::MatchNoCaseForAConstructorUnderAWrittenMotive {
                of: of_an_elim(),
                data_type: Box::new(declared("Tree")),
                left_out: vec![missing_cases::LeftOut {
                    constructor: declared("nil"),
                    case: skeleton(None, 1, vec![con("nil", 0)]),
                }],
                of_its_block: true,
            },
        ),
        sample(
            "an equation rules the case out",
            Bears,
            unreachable_clause::Finding::MatchUnreachableClause {
                of: of_f(),
                clause: Box::new(clause(2)),
                case: Box::new(of_f().label),
                ruled_out: unreachable_clause::RuledOut::Refuted {
                    by: Some(s.equation()),
                },
            },
        ),
        sample(
            "a case of an elim expression",
            Bears,
            unreachable_clause::Finding::MatchUnreachableClause {
                of: of_an_elim(),
                clause: Box::new(clause(1)),
                case: Box::new(of_an_elim().label),
                ruled_out: unreachable_clause::RuledOut::Refuted {
                    by: Some(s.equation()),
                },
            },
        ),
        sample(
            "refuted, and by which equation is not known",
            Bears,
            unreachable_clause::Finding::MatchUnreachableClause {
                of: of_f(),
                clause: Box::new(clause(2)),
                case: Box::new(of_f().label),
                ruled_out: unreachable_clause::RuledOut::Refuted { by: None },
            },
        ),
        sample(
            "the indices had decided another value",
            Bears,
            unreachable_clause::Finding::MatchUnreachableClause {
                of: of_f(),
                clause: Box::new(clause(2)),
                case: Box::new(of_f().label),
                ruled_out: unreachable_clause::RuledOut::Decided {
                    value: s.valued("g a", "ℕ"),
                },
            },
        ),
        sample(
            "a function type",
            Bears,
            expected_data_type::Finding::MatchOnNoDataType {
                of: of_f(),
                matched: Some(s.boxed("x")),
                scrutinee: s.valued("a", "ℕ → ℕ"),
                head: HeadKind::Pi,
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "a cubical subtype",
            Bears,
            expected_data_type::Finding::MatchOnNoDataType {
                of: of_f(),
                matched: Some(s.boxed("x")),
                scrutinee: s.valued("a", "ℕ"),
                head: HeadKind::Subtype,
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "a record type",
            Bears,
            expected_data_type::Finding::MatchOnNoDataType {
                of: of_f(),
                matched: None,
                scrutinee: s.valued("a", "ℕ × ℕ"),
                head: HeadKind::Record,
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "a type that does not compute",
            Bears,
            expected_data_type::Finding::MatchOnNoDataType {
                of: of_f(),
                matched: Some(s.boxed("x")),
                scrutinee: s.valued("a", "T b"),
                head: HeadKind::Stuck,
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "a type that is only sealed",
            NoAdvice,
            expected_data_type::Finding::MatchOnNoDataType {
                of: of_f(),
                matched: Some(s.boxed("x")),
                scrutinee: s.valued("a", "T b"),
                head: HeadKind::Stuck,
                reason: Reason(vec![reason::Clause::WaitsOn {
                    of: reason::Waits::AType,
                    definition: declared("Nat"),
                    remedy: reason::Remedy::Unfold { in_a_body: true },
                    a_trial_unfolds_it: true,
                }]),
            },
        ),
        sample(
            "a data type",
            Bears,
            expected_record::Finding::MatchTuplePatternAtNoRecord {
                of: of_f(),
                matched: Some(s.boxed("x")),
                slot: s.valued("a", "ℕ"),
                head: HeadKind::Data,
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "a type that does not compute",
            Bears,
            expected_record::Finding::MatchTuplePatternAtNoRecord {
                of: of_f(),
                matched: None,
                slot: s.valued("a", "T b"),
                head: HeadKind::Stuck,
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "a type that is only sealed",
            NoAdvice,
            expected_record::Finding::MatchTuplePatternAtNoRecord {
                of: of_f(),
                matched: None,
                slot: s.valued("a", "T b"),
                head: HeadKind::Stuck,
                reason: Reason(vec![reason::Clause::WaitsOn {
                    of: reason::Waits::AType,
                    definition: declared("Nat"),
                    remedy: reason::Remedy::Unfold { in_a_body: true },
                    a_trial_unfolds_it: true,
                }]),
            },
        ),
        sample(
            "a universe",
            Bears,
            expected_record::Finding::MatchTuplePatternAtNoRecord {
                of: of_f(),
                matched: None,
                slot: s.valued("a", "ℕ"),
                head: HeadKind::Universe,
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "",
            Bears,
            expected_record::Finding::MatchRecordsPatternAtNoRecord {
                of: of_f(),
                matched: Some(s.boxed("x")),
                slot: s.valued("a", "ℕ"),
                head: HeadKind::Data,
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "",
            Bears,
            expected_type::Finding::MatchGoalIsAPretype {
                of: of_f(),
                goal: s.t("ℕ → ℕ"),
                asked: asked(Rule::Split, Premise::GoalSort),
            },
        ),
        sample(
            "",
            Bears,
            expected_function_type::Finding::MatchGoalIsNoFunction {
                of: of_an_elim(),
                goal: s.t("ℕ"),
                head: HeadKind::Data,
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "a type that is only sealed",
            NoAdvice,
            expected_function_type::Finding::MatchGoalIsNoFunction {
                of: of_an_elim(),
                goal: s.t("T b"),
                head: HeadKind::Stuck,
                reason: Reason(vec![reason::Clause::WaitsOn {
                    of: reason::Waits::AType,
                    definition: declared("Nat"),
                    remedy: reason::Remedy::Unfold { in_a_body: true },
                    a_trial_unfolds_it: true,
                }]),
            },
        ),
        sample(
            "a function type with no explicit argument to match on",
            Bears,
            expected_function_type::Finding::MatchGoalHasNoArgumentToMatchOn {
                of: of_an_elim(),
                goal: s.t("ℕ → ℕ"),
                lacks: expected_function_type::NoArgumentToMatchOn::None {
                    rest: s.t("ℕ"),
                    head: HeadKind::Data,
                },
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "its first explicit argument is a dimension",
            Bears,
            expected_function_type::Finding::MatchGoalHasNoArgumentToMatchOn {
                of: of_an_elim(),
                goal: s.t("ℕ → ℕ"),
                lacks: expected_function_type::NoArgumentToMatchOn::OfABinderSort {
                    sort: crate::matter::clauses::BinderSort::Interval,
                },
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "its first explicit argument's type is no data type",
            Bears,
            expected_function_type::Finding::MatchGoalHasNoArgumentToMatchOn {
                of: of_an_elim(),
                goal: s.t("ℕ → ℕ"),
                lacks: expected_function_type::NoArgumentToMatchOn::AtNoDataType {
                    ty: s.t("ℕ × ℕ"),
                    head: HeadKind::Record,
                },
                reason: Reason(Vec::new()),
            },
        ),
        sample(
            "",
            Bears,
            Mismatch::MatchConstructorPatternAtADecidedValue {
                of: of_f(),
                slot: s.valued("g a", "ℕ"),
            },
        ),
        sample(
            "",
            Bears,
            Mismatch::TuplePatternOfAnotherLength {
                written: 3,
                expected: s.t("ℕ × ℕ"),
                wanted: 2,
                reason: Reason(Vec::new()),
                in_the_match: Some(of_f()),
                matched: Some(s.boxed("p")),
            },
        ),
        sample(
            "",
            NoAdvice,
            clause_not_confirmed::Finding::MatchClauseDoesNotHoldByComputation {
                of: of_f(),
                clause: Box::new(clause(2)),
                over: vec![s.entry("n")],
                compared: s.either_way(),
            },
        ),
        sample(
            "",
            Bears,
            depends_on_unadmitted::Finding::MatchNeedsDerivedDefinitionsThatWereNotAdmitted {
                of: of_f(),
                data_type: Box::new(declared("D")),
                wanted: Derived::Below,
                asked: asked(Rule::Rec, Premise::Declared),
            },
        ),
    ]
}

#[test]
fn each_says_what_to_write_and_says_it_first() {
    held_to_the_form(samples(&Terms::harvested()));
}

#[test]
fn the_words_are_the_goldens() {
    pinned("tree", samples(&Terms::harvested()));
}
