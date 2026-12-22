// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The index equations (sections 6, 7 and 15): samples of their refusals.

use super::{Advice, Sample, Terms, declared, name, of_an_elim, of_f, sample};
use super::{held_to_the_form, pinned};
use crate::matter::index_equation_not_solved::Finding as Stuck;
use crate::matter::matches::{
    Arose, CubeOrigin, Entry, FreePart, HangsOn, HeadKind, MayComputeBy, Near, NotBefore, Of, Side,
    SolvedWhole, Stands, ValueKind,
};
use crate::matter::reason::{self, Reason};

/// A finding of a stuck equation: the six fields that all have, then its own.
macro_rules! stuck {
    ($s:expr, $of:expr, $variant:ident { $($field:ident : $value:expr),* $(,)? }) => {
        stuck!($s, $of, None, $variant { $($field: $value),* })
    };
    ($s:expr, $of:expr, $chosen:expr, $variant:ident { $($field:ident : $value:expr),* $(,)? }) => {
        Stuck::$variant {
            of: $of,
            equation: $s.equation(),
            constructor: Some(Box::new(declared("c"))),
            arose: Arose::Case,
            chosen: $chosen,
            $($field: $value),*
        }
    };
}

pub(super) fn samples(s: &Terms) -> Vec<Sample> {
    use Advice::{Bears, MayNotBear};
    let stuck_on = |of: Box<Of>, what_is_near: Option<Near>, reason: Vec<reason::Clause>| {
        stuck!(
            s,
            of,
            MatchNoStepSolvesTheEquation {
                ty_head: HeadKind::Data,
                target_head: ValueKind::Con,
                scrutinee_head: ValueKind::Other,
                near: what_is_near,
                reason: Reason(reason),
            }
        )
    };
    let no_step = |of: Box<Of>, near: Option<Near>| stuck_on(of, near, Vec::new());
    let waits_on = |definition: &str, remedy: reason::Remedy| reason::Clause::WaitsOn {
        of: reason::Waits::AValue,
        definition: declared(definition),
        a_trial_unfolds_it: matches!(remedy, reason::Remedy::Unfold { .. }),
        remedy,
    };
    vec![
        sample(
            "what its type names has not been sought",
            Bears,
            Stuck::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
                of: of_f(),
                entry: s.boxed("y"),
                not_before: s.not_before("a", None),
            },
        ),
        sample(
            "its type names a later argument",
            Bears,
            Stuck::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
                of: of_f(),
                entry: s.boxed("y"),
                not_before: s.not_before("a", Some("n")),
            },
        ),
        sample(
            "its type names what is matched on",
            Bears,
            Stuck::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
                of: of_f(),
                entry: s.boxed("y"),
                not_before: s.not_before("a", Some("a")),
            },
        ),
        sample(
            "",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                    entry: s.boxed("y"),
                    not_before: s.not_before("p", None),
                    at_a_record_type: false,
                }
            ),
        ),
        sample(
            "its type names a later argument",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                    entry: s.boxed("y"),
                    not_before: s.not_before("p", Some("z")),
                    at_a_record_type: false,
                }
            ),
        ),
        sample(
            "at a record type",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                    entry: s.boxed("y"),
                    not_before: s.not_before("p", None),
                    at_a_record_type: true,
                }
            ),
        ),
        sample(
            "what it hangs on is known",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before("m", Some("z")),
                    solved_whole: Vec::new(),
                }
            ),
        ),
        sample(
            "it hangs on a field of a pattern, which is declared nowhere",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before_of(s.entry("m"), s.standing("z", 2, false, true)),
                    solved_whole: Vec::new(),
                }
            ),
        ),
        sample(
            "an earlier equation has solved a variable at a record type whole",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before("m", Some("z")),
                    solved_whole: vec![SolvedWhole {
                        variable: *s.boxed("a"),
                        at: HeadKind::Record,
                    }],
                }
            ),
        ),
        sample(
            "the variable that was solved whole stands at a declared record, where no tuple pattern can be written",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before("m", Some("z")),
                    solved_whole: vec![SolvedWhole {
                        variable: *s.boxed("a"),
                        at: HeadKind::DeclaredRecord,
                    }],
                }
            ),
        ),
        sample(
            "it has not been sought",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before("m", None),
                    solved_whole: Vec::new(),
                }
            ),
        ),
        sample(
            "the two sides are one",
            Bears,
            stuck!(s, of_f(), MatchEquationSidesAreTheSame {}),
        ),
        sample(
            "it hangs on a later argument",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchSolvingAnEquationLeavesBehindWhatDependsOnIt {
                    entry: s.boxed("v"),
                    not_before: s.not_before("n", Some("p"))
                }
            ),
        ),
        sample(
            "it hangs on the solved variable itself",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchSolvingAnEquationLeavesBehindWhatDependsOnIt {
                    entry: s.boxed("v"),
                    not_before: s.not_before("n", Some("n"))
                }
            ),
        ),
        sample(
            "something can be moved",
            Bears,
            stuck!(
                s,
                of_f(),
                Some(s.boxed("n")),
                MatchEquationSolvesAcrossADimensionWithFaces {
                    cube: CubeOrigin::Constructor {
                        constructor: Box::new(declared("loop"))
                    },
                    movable: vec![s.entry("z")],
                    at_a_record_type: false,
                }
            ),
        ),
        sample(
            "something can be moved, at a record type",
            Bears,
            stuck!(
                s,
                of_f(),
                Some(s.boxed("n")),
                MatchEquationSolvesAcrossADimensionWithFaces {
                    cube: CubeOrigin::Constructor {
                        constructor: Box::new(declared("loop"))
                    },
                    movable: vec![s.entry("z")],
                    at_a_record_type: true,
                }
            ),
        ),
        sample(
            "",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchTypeOfAnEquationDependsOnWhatItSolves {
                    not_before: s.not_before("n", Some("z"))
                }
            ),
        ),
        sample(
            "on the variable itself",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchTypeOfAnEquationDependsOnWhatItSolves {
                    not_before: s.not_before("n", Some("n"))
                }
            ),
        ),
        sample(
            "a crossing",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: s.not_before("n₁", Some("n₂"))
                }
            ),
        ),
        sample(
            "a crossing of two declared arguments, in the text's order",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: s.not_before_of(
                        s.standing("n₁", 1, true, true),
                        s.standing("n₂", 3, true, true)
                    )
                }
            ),
        ),
        sample(
            "a crossing of two declared arguments, the later typed over the earlier",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: Box::new(NotBefore {
                        hangs_on: Some(HangsOn {
                            entry: s.standing("n₂", 3, true, true),
                            typed_over_before: true,
                        }),
                        ..*s.not_before_of(
                            s.standing("n₁", 1, true, true),
                            s.standing("n₂", 3, true, true)
                        )
                    })
                }
            ),
        ),
        sample(
            "a crossing: the later is a field of a pattern, the earlier an argument that no clause names",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: s.not_before_of(
                        s.standing("x", 1, true, false),
                        s.standing("z", 2, false, true)
                    )
                }
            ),
        ),
        sample(
            "a crossing: the earlier is a component of a variable that the equations opened",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: s.not_before_of(
                        Entry {
                            stands: Some(Stands {
                                argument: 1,
                                whole: false,
                                named_in_the_text: false,
                                part_of: Some(name("env")),
                            }),
                            ..s.entry("env.constants")
                        },
                        s.standing("k", 2, true, true)
                    )
                }
            ),
        ),
        sample(
            "a crossing: and that variable is an implicit argument that no clause binds",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: vec![name("env")],
                    not_before: s.not_before_of(
                        Entry {
                            stands: Some(Stands {
                                argument: 1,
                                whole: false,
                                named_in_the_text: false,
                                part_of: Some(name("env")),
                            }),
                            ..s.entry("env.constants")
                        },
                        s.standing("k", 2, true, true)
                    )
                }
            ),
        ),
        sample(
            "a crossing: the match binds them against the text's order",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: s.not_before_of(
                        s.standing("w", 2, true, true),
                        s.standing("q", 1, false, true)
                    )
                }
            ),
        ),
        sample(
            "a crossing: what it hangs on has not been sought",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: s.not_before("n₁", None)
                }
            ),
        ),
        sample(
            "the other side depends on the variable itself",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: s.not_before("n", Some("n"))
                }
            ),
        ),
        sample(
            "a part of the side can change",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                    side: Side::Target,
                    could_be: s.boxed("n"),
                    part: Some(Box::new(FreePart {
                        term: s.t("g a"),
                        by: MayComputeBy::AnOuterVariable {
                            variable: name("g"),
                        },
                    })),
                    reason: Reason(Vec::new()),
                }
            ),
        ),
        sample(
            "a part is stuck on a sealed definition",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                    side: Side::Target,
                    could_be: s.boxed("n"),
                    part: Some(Box::new(FreePart {
                        term: s.t("g a"),
                        by: MayComputeBy::ASealedDefinition {
                            definition: declared("g"),
                        },
                    })),
                    reason: Reason(vec![reason::Clause::WaitsOn {
                        of: reason::Waits::AValue,
                        definition: declared("g"),
                        remedy: reason::Remedy::Unfold { in_a_body: true },
                        a_trial_unfolds_it: true,
                    }]),
                }
            ),
        ),
        sample(
            "a part is stuck on a sealed definition that this module may not unfold",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                    side: Side::Target,
                    could_be: s.boxed("n"),
                    part: Some(Box::new(FreePart {
                        term: s.t("g a"),
                        by: MayComputeBy::ASealedDefinition {
                            definition: declared("g"),
                        },
                    })),
                    reason: Reason(vec![reason::Clause::WaitsOn {
                        of: reason::Waits::AValue,
                        definition: declared("g"),
                        remedy: reason::Remedy::ALemma,
                        a_trial_unfolds_it: false,
                    }]),
                }
            ),
        ),
        sample(
            "a part is stuck on a definition with holes",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                    side: Side::Target,
                    could_be: s.boxed("n"),
                    part: Some(Box::new(FreePart {
                        term: s.t("g a"),
                        by: MayComputeBy::ADefinitionWithHoles {
                            definition: declared("g"),
                        },
                    })),
                    reason: Reason(Vec::new()),
                }
            ),
        ),
        sample(
            "why a part may compute further is not seen at its head",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                    side: Side::Target,
                    could_be: s.boxed("n"),
                    part: Some(Box::new(FreePart {
                        term: s.t("g a"),
                        by: MayComputeBy::SomethingElse,
                    })),
                    reason: Reason(Vec::new()),
                }
            ),
        ),
        sample(
            "every part is a component of the variable already",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                    side: Side::Scrutinee,
                    could_be: s.boxed("m"),
                    part: None,
                    reason: Reason(Vec::new()),
                }
            ),
        ),
        sample(
            "near: the sides are one",
            Bears,
            no_step(of_f(), Some(Near::SidesAreOne)),
        ),
        sample(
            "near: the sides convert",
            Bears,
            no_step(of_f(), Some(Near::SidesConvert)),
        ),
        sample(
            "near: the same constructor of an indexed family",
            MayNotBear,
            no_step(of_f(), Some(Near::HeadsAtAnIndexedFamily)),
        ),
        sample(
            "near: two constructors of a type with path constructors",
            MayNotBear,
            no_step(of_f(), Some(Near::HeadsAtPathConstructors)),
        ),
        sample(
            "near: a cycle at no live variable",
            MayNotBear,
            no_step(of_f(), Some(Near::CycleAtNoLiveVariable)),
        ),
        sample("nothing near, by clauses", Bears, no_step(of_f(), None)),
        sample(
            "nothing near, in an elim expression",
            Bears,
            no_step(of_an_elim(), None),
        ),
        sample(
            "the sides are stuck on definitions that do not unfold, of which this module may unfold one",
            Bears,
            stuck_on(
                of_f(),
                None,
                vec![
                    waits_on("g", reason::Remedy::Unfold { in_a_body: true }),
                    waits_on("h", reason::Remedy::ALemma),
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
    pinned("equations", samples(&Terms::harvested()));
}
