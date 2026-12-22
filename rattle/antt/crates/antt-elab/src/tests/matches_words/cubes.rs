// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cubes, pretypes and blocks of functions (sections 11.9, 14 and 15): samples of their refusals.

use super::{Advice, Sample, Terms, declared, name, of_an_elim, of_f, sample};
use super::{held_to_the_form, pinned};
use crate::matter::matches::{
    Bar, Barred, ClosedBy, CubeOrigin, Cut, FaceKind, Hypothesis, HypothesisOf,
};
use crate::matter::not_yet_supported::Finding as NotYetSupported;
use crate::matter::{boundary_mismatch, type_mismatch};

pub(super) fn samples(s: &Terms) -> Vec<Sample> {
    use Advice::{Bears, MayNotBear};
    let inside = |kind: FaceKind| NotYetSupported::MatchSplitInsideACube {
        of: of_f(),
        matched: s.boxed("x"),
        cube: CubeOrigin::Constructor {
            constructor: Box::new(declared("squash")),
        },
        face: s.t("φ"),
        kind,
    };
    let members = || vec![declared("f"), declared("g")];
    let nothing_to_recurse_on = |barred: Vec<Barred>, calls: bool, called: bool| {
        NotYetSupported::MatchMutualFunctionHasNoArgumentToRecurseOn {
            of: of_f(),
            function: declared("g"),
            barred,
            calls,
            called,
            parted: None,
        }
    };
    let variables = || vec![s.entry("x"), s.entry("y")];
    let face_showing = |cube: CubeOrigin, hypotheses: Vec<Hypothesis>| {
        boundary_mismatch::Finding::MatchFaceNotMet {
            of: of_f(),
            cube,
            copied_by: None,
            face: s.t("φ"),
            compared: s.demanded(),
            entries: Vec::new(),
            hypotheses,
            under_equations: None,
        }
    };
    let face = |cube: CubeOrigin| face_showing(cube, Vec::new());
    vec![
        sample(
            "the face is a recursive field",
            MayNotBear,
            inside(FaceKind::Hypothesis),
        ),
        sample("a composition", MayNotBear, inside(FaceKind::Composite)),
        sample("a coercion", MayNotBear, inside(FaceKind::Coercion)),
        sample(
            "the result type's own boundary",
            MayNotBear,
            inside(FaceKind::Goal),
        ),
        sample(
            "",
            Bears,
            crate::matter::unsupported::Finding::MatchPatternAtAPretype {
                of: of_f(),
                entry: s.boxed("y"),
            },
        ),
        sample(
            "at a dimension",
            Bears,
            type_mismatch::Finding::MatchPatternAtADimension {
                of: of_f(),
                entry: Box::new(crate::matter::matches::Entry {
                    ty: None,
                    kind: crate::matter::matches::EntryKind::Cube,
                    ..s.entry("i")
                }),
            },
        ),
        sample(
            "a proof",
            Bears,
            NotYetSupported::MatchProofAmongTheArguments { of: of_f() },
        ),
        sample(
            "a call, where an argument that is left to the body cannot be bound again",
            Bears,
            NotYetSupported::MatchCallBesideADimensionOrAnArgumentAtAPretype {
                of: of_f(),
                entry: s.boxed("y"),
            },
        ),
        sample(
            "the signature",
            Bears,
            NotYetSupported::MatchMutualFunctionsRecurseOnUnrelatedTypes {
                of: of_f(),
                members: members(),
                variables: variables(),
                parted: None,
            },
        ),
        sample(
            "the signature; the block can be cut",
            Bears,
            NotYetSupported::MatchMutualFunctionsRecurseOnUnrelatedTypes {
                of: of_f(),
                members: ["f", "g", "h", "k", "l"].map(declared).into(),
                variables: variables(),
                parted: Some(Box::new(Cut {
                    first: ["f", "g", "h"].map(declared).into(),
                    then: ["k", "l"].map(declared).into(),
                })),
            },
        ),
        sample(
            "the parameters",
            Bears,
            NotYetSupported::MatchMutualFunctionsDifferInParameters {
                of: of_f(),
                members: members(),
                variables: variables(),
                compared: s.either_way(),
                parted: None,
            },
        ),
        sample(
            "the level arguments",
            Bears,
            NotYetSupported::MatchMutualFunctionsDifferInLevelArguments {
                of: of_f(),
                members: members(),
                variables: variables(),
            },
        ),
        sample(
            "a parameter's kind",
            Bears,
            NotYetSupported::MatchMutualFunctionsDifferInTheKindOfAParameter {
                of: of_f(),
                members: members(),
                variables: variables(),
                position: 2,
                cannot_be_shared: false,
            },
        ),
        sample(
            "a parameter that cannot be shared",
            Bears,
            NotYetSupported::MatchMutualFunctionsDifferInTheKindOfAParameter {
                of: of_f(),
                members: members(),
                variables: variables(),
                position: 2,
                cannot_be_shared: true,
            },
        ),
        sample(
            "an argument that cannot be bound again",
            Bears,
            NotYetSupported::MatchMutualFunctionHasADimensionOrAnArgumentAtAPretype {
                of: of_f(),
                members: members(),
                variables: variables(),
                entry: s.boxed("i"),
            },
        ),
        sample(
            "no constructor is written; nothing of the block calls it",
            Bears,
            nothing_to_recurse_on(Vec::new(), true, false),
        ),
        sample(
            "no constructor is written; the block calls it, and it calls nothing of the block",
            Bears,
            nothing_to_recurse_on(Vec::new(), false, true),
        ),
        sample(
            "no constructor is written; it calls and is called",
            Bears,
            nothing_to_recurse_on(Vec::new(), true, true),
        ),
        sample(
            "a variable in some clause, at a type with no recursion but at the first match; and no data type",
            Bears,
            nothing_to_recurse_on(
                vec![
                    Barred {
                        argument: 1,
                        bar: Bar::NoBelow {
                            closed_by: ClosedBy::Mutual,
                            in_every_clause: false,
                        },
                    },
                    Barred {
                        argument: 3,
                        bar: Bar::NoDataType,
                    },
                ],
                true,
                true,
            ),
        ),
        sample(
            "no data type",
            Bears,
            nothing_to_recurse_on(
                vec![Barred {
                    argument: 2,
                    bar: Bar::NoDataType,
                }],
                false,
                false,
            ),
        ),
        sample(
            "the universes",
            Advice::None,
            type_mismatch::Finding::MutualFunctionsInDifferentUniverses {
                function: declared("g"),
                first: Box::new(declared("f")),
                parted: None,
            },
        ),
        sample(
            "a path constructor's face",
            Bears,
            face(CubeOrigin::Constructor {
                constructor: Box::new(declared("loop")),
            }),
        ),
        sample("the result type's", Bears, face(CubeOrigin::Goal)),
        sample(
            "the values show the record of the recursion's hypotheses",
            Bears,
            face_showing(
                CubeOrigin::Goal,
                vec![Hypothesis {
                    shown_as: name("H"),
                    what: HypothesisOf::Record,
                }],
            ),
        ),
        sample(
            "in an elim expression, whose author names a hypothesis and writes no call",
            Bears,
            boundary_mismatch::Finding::MatchFaceNotMet {
                of: of_an_elim(),
                cube: CubeOrigin::Goal,
                copied_by: None,
                face: s.t("φ"),
                compared: s.demanded(),
                entries: Vec::new(),
                hypotheses: vec![Hypothesis {
                    shown_as: name("hn"),
                    what: HypothesisOf::Field {
                        field: Some(s.t("n")),
                    },
                }],
                under_equations: None,
            },
        ),
        sample(
            "the match carries index equations",
            Bears,
            boundary_mismatch::Finding::MatchFaceNotMet {
                of: of_f(),
                cube: CubeOrigin::Goal,
                copied_by: None,
                face: s.t("φ"),
                compared: s.demanded(),
                entries: Vec::new(),
                hypotheses: Vec::new(),
                under_equations: Some(Box::new(boundary_mismatch::UnderEquations {
                    proofs: vec![name("q")],
                    moved: false,
                    plainly: Some(boundary_mismatch::Plainly::Differ {
                        found: s.t("m"),
                        required: s.t("suc m"),
                        in_antts_notation: false,
                    }),
                })),
            },
        ),
        sample(
            "the match carries index equations; the value that is wanted is not vouched for as source",
            Bears,
            boundary_mismatch::Finding::MatchFaceNotMet {
                of: of_f(),
                cube: CubeOrigin::Goal,
                copied_by: None,
                face: s.t("φ"),
                compared: s.demanded(),
                entries: Vec::new(),
                hypotheses: Vec::new(),
                under_equations: Some(Box::new(boundary_mismatch::UnderEquations {
                    proofs: vec![name("q")],
                    moved: false,
                    plainly: Some(boundary_mismatch::Plainly::Differ {
                        found: s.t("m"),
                        required: s.t("g a"),
                        in_antts_notation: true,
                    }),
                })),
            },
        ),
        sample(
            "under index equations a recursive call's value and the hypothesis differ in the proofs alone",
            Bears,
            boundary_mismatch::Finding::MatchFaceNotMet {
                of: of_f(),
                cube: CubeOrigin::Goal,
                copied_by: None,
                face: s.t("φ"),
                compared: s.demanded(),
                entries: Vec::new(),
                hypotheses: vec![Hypothesis {
                    shown_as: name("hn"),
                    what: HypothesisOf::Field {
                        field: Some(s.t("n")),
                    },
                }],
                under_equations: Some(Box::new(boundary_mismatch::UnderEquations {
                    proofs: vec![name("q")],
                    moved: false,
                    plainly: Some(boundary_mismatch::Plainly::PrintedAlike { both: s.t("g a") }),
                })),
            },
        ),
        sample(
            "at an indexed type the end point is a coercion",
            Bears,
            boundary_mismatch::Finding::MatchFaceNotMet {
                of: of_f(),
                cube: CubeOrigin::Constructor {
                    constructor: Box::new(declared("c")),
                },
                copied_by: None,
                face: s.t("φ"),
                compared: s.demanded(),
                entries: Vec::new(),
                hypotheses: Vec::new(),
                under_equations: Some(Box::new(boundary_mismatch::UnderEquations {
                    proofs: Vec::new(),
                    moved: true,
                    plainly: None,
                })),
            },
        ),
        sample(
            "the values show two hypotheses",
            Bears,
            face_showing(
                CubeOrigin::Goal,
                vec![
                    Hypothesis {
                        shown_as: name("hn"),
                        what: HypothesisOf::Field {
                            field: Some(s.t("n")),
                        },
                    },
                    Hypothesis {
                        shown_as: name("hm"),
                        what: HypothesisOf::Field { field: None },
                    },
                ],
            ),
        ),
    ]
}

#[test]
fn each_says_what_to_write_and_says_it_first() {
    held_to_the_form(samples(&Terms::harvested()));
}

#[test]
fn the_words_are_the_goldens() {
    pinned("cubes", samples(&Terms::harvested()));
}
