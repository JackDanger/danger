// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guards for the choice of what conversion unfolds first (the case
//! "Two different definitions"): of two different definitions the one whose module stands higher in the
//! import graph unfolds, and of two of one module the one admitted later, so whichever reaches the other goes first. Each text of the library fixture `unfolding` is cheap under that rule and was written to make
//! another rule lose: the decision's addendum says which rule, and by how much. The fixture gate holds that the texts
//! are admitted. This test holds what they cost, since some of those rules leave a text admitted and many times dearer.

use antt_elab::session::Status;
use std::path::Path;

/// The status of `decl` in the module `name` of the library, checked as a file, with its elaboration and kernel steps.
fn check(name: &'static str, decl: &'static str) -> (Status, u64, u64) {
    antt_terms::with_large_stack(move |stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!(
                "../../fixtures/surface/libraries/unfolding/src/{name}.antt"
            ))
            .canonicalize()
            .expect("the fixture beside crates/");
        let src = std::fs::read_to_string(&path).expect("readable");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        assert!(
            checked.stopped.is_none(),
            "{name}: the check stopped early: {:?}",
            checked.stopped
        );
        let d = (checked.decls.iter())
            .find(|d| d.name == decl)
            .unwrap_or_else(|| panic!("{name}: no declaration {decl}"));
        (d.status, d.steps.elaboration, d.steps.kernel)
    })
}

/// Module, declaration, and its elaboration and kernel steps when set. The bound is twice each figure.
const WHEN_SET: &[(&str, &str, u64, u64)] = &[
    ("AnAliasKeepsTheTurnFromItsArgument", "t", 427, 470),
    ("AnAliasKeepsTheTurnFromItsArgument", "tr", 427, 470),
    ("ANotationKeepsTheTurnFromItsArgument", "t", 657, 721),
    (
        "AConstructorsWrapperKeepsTheTurnFromItsArgument",
        "t",
        527,
        572,
    ),
    ("AnObjectMapMeetsItsFunctorFolded", "t", 269, 348),
    ("AWideObjectMapMeetsItsFunctorFolded", "t", 181, 232),
    (
        "AnAliasThatUsesItsVariableSixTimesIsMetFolded",
        "t",
        269,
        348,
    ),
    (
        "TwentyComparisonsOfAnObjectMapWithItsFunctor",
        "t",
        1_122,
        1_424,
    ),
    (
        "AnAliasThatUsesItsVariableSixtyTimesIsMetFolded",
        "t",
        2_544,
        2_662,
    ),
    ("ABodyOfSixtyFourNodesIsNoCliff", "t", 448, 491),
    ("ABodyOfSixtyFiveNodesIsNoCliff", "t", 448, 491),
    ("AHeadBehindAWrapperIsNotMetTooSoon", "t", 559, 605),
    ("TheSideThatNeedNotUnfoldStaysFolded", "t", 228, 227),
    ("UsesFun3", "t", 427, 470),
];

#[test]
fn the_texts_written_against_other_rules_stay_cheap() {
    let mut dear = Vec::new();
    for &(name, decl, e, k) in WHEN_SET {
        let (status, e_now, k_now) = check(name, decl);
        if status != Status::Admitted {
            dear.push(format!(
                "{name}.{decl}: not admitted ({status:?}) after {e_now} elaboration and {k_now} kernel steps; {e} and {k} when set"
            ));
        } else if e_now > 2 * e || k_now > 2 * k {
            dear.push(format!(
                "{name}.{decl}: {e_now} elaboration and {k_now} kernel steps; {e} and {k} when set"
            ));
        }
    }
    assert!(
        dear.is_empty(),
        "these declarations are no longer admitted within twice the steps that they took when set \
         (fixtures/surface/libraries/unfolding/README.md says what each text guards):\n{}",
        dear.join("\n")
    );
}

/// Fun3 and Fun4 differ in their names alone. FunLifted holds the same function and one import line more, which
/// nothing uses.
#[test]
fn neither_a_modules_name_nor_an_unused_import_line_moves_a_step() {
    let fun3 = check("UsesFun3", "t");
    for other in ["UsesFun4", "UsesFunLifted"] {
        assert_eq!(
            fun3,
            check(other, "t"),
            "status, elaboration steps and kernel steps of `t`: UsesFun3 (left) against {other} (right)"
        );
    }
}

/// The two modules differ by one node in a body that is never opened.
#[test]
fn one_node_more_in_a_body_moves_no_step() {
    assert_eq!(
        check("ABodyOfSixtyFourNodesIsNoCliff", "t"),
        check("ABodyOfSixtyFiveNodesIsNoCliff", "t"),
        "status, elaboration steps and kernel steps of `t`: a body of 64 nodes (left) against one of 65 (right)"
    );
}
