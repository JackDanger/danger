// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Section 14, and what section 11 says of a cube (11.3's pool; 11.5's premise 2; 11.9.3, 6), on the model's dimensions:
//! run texts of the specification's own, through the model's reader and the whole crate.
//!
//! The texts lie under `tests/fx/cubes`, each in a folder of its name in the harness (harness/terms/fx), as they stand
//! there: `Prelude`; `src`, an author's clauses; `hand`, the term written by hand by the rules, which antt's kernel
//! admits; `stated`, each clause stated of the compiler's term; `agree`, the compiler's term stated equal to the hand's at
//! open arguments. A file that the model's reader cannot read, or whose statement the model's conversion cannot hold, is
//! left out.

use std::rc::Rc;

use crate::model::read::{Program, Serve};
use crate::model::{M, Model};
use crate::text::Function;
use crate::why::{Ended, Why};
use crate::{rec, tree};

enum Says {
    /// Every file is read, and the statements, this many, all hold by conversion.
    Admitted(usize),
    /// `src` is refused: the refusal's variant.
    Refused(&'static str),
}
use Says::{Admitted, Refused};

struct Fixture {
    name: &'static str,
    /// In the order in which the harness reads them.
    files: &'static [&'static str],
    says: Says,
}

/// How many statements were read, all of which hold; or what went wrong: a refusal's variant, the reader's own words,
/// or the statements that do not hold.
fn run(files: &[&str]) -> Result<usize, String> {
    let mut p = Program::new();
    let serve: Serve = Rc::new(rec::serve);
    let told = |m: &mut Model, ended| match ended {
        Ended::Refused(failed) => match (failed.into_parts().0, m.refused_call.take()) {
            // A call's refusal leaves the body by this road.
            (Why::RefusedOutside, Some(call)) => call.into_parts().0.name().to_owned(),
            (why, _) => why.name().to_owned(),
        },
        Ended::Stopped(_) => "a stop".to_owned(),
    };
    let closed = |m: &Model, term: &crate::model::Term| {
        assert!(
            m.unbound(term).is_empty(),
            "an emitted term names a binder that nothing above it binds"
        );
    };
    let mut compile = |m: &mut Model, f: &Function<M>| {
        let made = tree::compile(m, f).map_err(|ended| told(m, ended))?;
        closed(m, &made);
        Ok(made)
    };
    p.compile_block = Some(Rc::new(move |m, block| {
        let made = tree::compile_block(m, block).map_err(|ended| told(m, ended))?;
        made.iter().for_each(|term| closed(m, term));
        Ok(made)
    }));
    for file in files {
        p.read(file, &serve, &mut compile)?;
    }
    let fail: Vec<&str> = (p.statements.iter().filter(|s| !s.1))
        .map(|s| s.0.as_str())
        .collect();
    if fail.is_empty() {
        Ok(p.statements.len())
    } else {
        Err(format!("these do not hold: {}", fail.join(" ")))
    }
}

#[test]
fn each_text_ends_as_under_the_real_judge() {
    let mut wrong = Vec::new();
    for fixture in FIXTURES {
        match (run(fixture.files), &fixture.says) {
            (Ok(statements), Admitted(wanted)) if statements == *wanted => {}
            (Err(why), Refused(wanted)) if why == *wanted => {}
            (Ok(statements), _) => wrong.push(format!("{}: {statements} statements", fixture.name)),
            (Err(why), _) => wrong.push(format!("{}: {why}", fixture.name)),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

const FIXTURES: &[Fixture] = &[
    // ---- 14.2
    Fixture {
        name: "B.H1",
        files: &[
            include_str!("../../tests/fx/cubes/B.H1/Prelude.antt"),
            include_str!("../../tests/fx/cubes/B.H1/src.antt"),
            include_str!("../../tests/fx/cubes/B.H1/hand.antt"),
            include_str!("../../tests/fx/cubes/B.H1/stated.antt"),
            include_str!("../../tests/fx/cubes/B.H1/agree.antt"),
        ],
        says: Admitted(7),
    },
    Fixture {
        name: "walk4.U3-fix-a-term.z0-then-susp",
        files: &[
            include_str!("../../tests/fx/cubes/walk4.U3-fix-a-term.z0-then-susp/Prelude.antt"),
            include_str!("../../tests/fx/cubes/walk4.U3-fix-a-term.z0-then-susp/src.antt"),
            include_str!("../../tests/fx/cubes/walk4.U3-fix-a-term.z0-then-susp/hand.antt"),
            include_str!("../../tests/fx/cubes/walk4.U3-fix-a-term.z0-then-susp/stated.antt"),
            include_str!("../../tests/fx/cubes/walk4.U3-fix-a-term.z0-then-susp/agree.antt"),
        ],
        says: Admitted(7),
    },
    // ---- 14.3
    Fixture {
        name: "C.TC1-moves",
        files: &[
            include_str!("../../tests/fx/cubes/C.TC1-moves/Prelude.antt"),
            include_str!("../../tests/fx/cubes/C.TC1-moves/src.antt"),
            include_str!("../../tests/fx/cubes/C.TC1-moves/hand.antt"),
            include_str!("../../tests/fx/cubes/C.TC1-moves/stated.antt"),
            include_str!("../../tests/fx/cubes/C.TC1-moves/agree.antt"),
        ],
        says: Admitted(7),
    },
    Fixture {
        name: "X.TR16-cube-bound-again-by-J",
        files: &[
            include_str!("../../tests/fx/cubes/X.TR16-cube-bound-again-by-J/Prelude.antt"),
            include_str!("../../tests/fx/cubes/X.TR16-cube-bound-again-by-J/src.antt"),
            include_str!("../../tests/fx/cubes/X.TR16-cube-bound-again-by-J/hand.antt"),
            include_str!("../../tests/fx/cubes/X.TR16-cube-bound-again-by-J/stated.antt"),
            include_str!("../../tests/fx/cubes/X.TR16-cube-bound-again-by-J/agree.antt"),
        ],
        says: Admitted(7),
    },
    Fixture {
        name: "C.X4-call-varies-dimensions-by-hand",
        files: &[
            include_str!("../../tests/fx/cubes/C.X4-call-varies-dimensions-by-hand/Prelude.antt"),
            include_str!("../../tests/fx/cubes/C.X4-call-varies-dimensions-by-hand/src.antt"),
            include_str!("../../tests/fx/cubes/C.X4-call-varies-dimensions-by-hand/hand.antt"),
            include_str!("../../tests/fx/cubes/C.X4-call-varies-dimensions-by-hand/stated.antt"),
            include_str!("../../tests/fx/cubes/C.X4-call-varies-dimensions-by-hand/agree.antt"),
        ],
        says: Admitted(5),
    },
    Fixture {
        name: "S.st-faces-t2-F1-dimension-through-the-type-of-lines-at-a-circle",
        files: &[
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t2-F1-dimension-through-the-type-of-lines-at-a-circle/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t2-F1-dimension-through-the-type-of-lines-at-a-circle/src.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t2-F1-dimension-through-the-type-of-lines-at-a-circle/hand.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t2-F1-dimension-through-the-type-of-lines-at-a-circle/stated.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t2-F1-dimension-through-the-type-of-lines-at-a-circle/agree.antt"
            ),
        ],
        says: Admitted(5),
    },
    // ---- 14.4 (a)
    Fixture {
        name: "S.st-faces-t2-G2-all-inside-by-position",
        files: &[
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t2-G2-all-inside-by-position/Prelude.antt"
            ),
            include_str!("../../tests/fx/cubes/S.st-faces-t2-G2-all-inside-by-position/src.antt"),
            include_str!("../../tests/fx/cubes/S.st-faces-t2-G2-all-inside-by-position/hand.antt"),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t2-G2-all-inside-by-position/stated.antt"
            ),
            include_str!("../../tests/fx/cubes/S.st-faces-t2-G2-all-inside-by-position/agree.antt"),
        ],
        says: Admitted(17),
    },
    Fixture {
        name: "S.st-faces-t3-M1-cube-then-own-dimension-then-split-inside",
        files: &[
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-M1-cube-then-own-dimension-then-split-inside/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-M1-cube-then-own-dimension-then-split-inside/src.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-M1-cube-then-own-dimension-then-split-inside/hand.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-M1-cube-then-own-dimension-then-split-inside/stated.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-M1-cube-then-own-dimension-then-split-inside/agree.antt"
            ),
        ],
        says: Admitted(9),
    },
    Fixture {
        name: "R.21.2.13-later-split-beneath-a-goals-boundary",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.21.2.13-later-split-beneath-a-goals-boundary/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.21.2.13-later-split-beneath-a-goals-boundary/src.antt"
            ),
        ],
        says: Admitted(0),
    },
    Fixture {
        name: "R.21.2.13-later-split-beneath-a-recursive-face",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.21.2.13-later-split-beneath-a-recursive-face/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.21.2.13-later-split-beneath-a-recursive-face/src.antt"
            ),
        ],
        says: Admitted(0),
    },
    Fixture {
        name: "R.21.2.13-later-split-beneath-a-recursive-face.remedy",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.21.2.13-later-split-beneath-a-recursive-face.remedy/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.21.2.13-later-split-beneath-a-recursive-face.remedy/src.antt"
            ),
        ],
        says: Admitted(0),
    },
    // ---- 14.4 (b)
    Fixture {
        name: "walk4.U3-fix-c-term.u3c-gb-cube-before-index",
        files: &[
            include_str!(
                "../../tests/fx/cubes/walk4.U3-fix-c-term.u3c-gb-cube-before-index/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/walk4.U3-fix-c-term.u3c-gb-cube-before-index/src.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/walk4.U3-fix-c-term.u3c-gb-cube-before-index/hand.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/walk4.U3-fix-c-term.u3c-gb-cube-before-index/stated.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/walk4.U3-fix-c-term.u3c-gb-cube-before-index/agree.antt"
            ),
        ],
        says: Admitted(7),
    },
    Fixture {
        name: "R.18.3-Stuck-CrossesACube-at-Field",
        files: &[
            include_str!("../../tests/fx/cubes/R.18.3-Stuck-CrossesACube-at-Field/Prelude.antt"),
            include_str!("../../tests/fx/cubes/R.18.3-Stuck-CrossesACube-at-Field/src.antt"),
        ],
        says: Admitted(0),
    },
    Fixture {
        name: "R.18.3-Stuck-CrossesACube-at-an-opening",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.18.3-Stuck-CrossesACube-at-an-opening/Prelude.antt"
            ),
            include_str!("../../tests/fx/cubes/R.18.3-Stuck-CrossesACube-at-an-opening/src.antt"),
        ],
        says: Refused("Stuck.CrossesACube"), // the real judge: IndexEquationNotSolved
    },
    Fixture {
        name: "R.21.2.23-solved-from-inside-a-cube",
        files: &[
            include_str!("../../tests/fx/cubes/R.21.2.23-solved-from-inside-a-cube/Prelude.antt"),
            include_str!("../../tests/fx/cubes/R.21.2.23-solved-from-inside-a-cube/src.antt"),
        ],
        says: Refused("Stuck.CrossesACube"), // the real judge: IndexEquationNotSolved
    },
    Fixture {
        name: "R.21.2.23-solved-from-inside-a-cube.remedy",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.21.2.23-solved-from-inside-a-cube.remedy/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.21.2.23-solved-from-inside-a-cube.remedy/src.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.21.2.23-solved-from-inside-a-cube.remedy/hand.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.21.2.23-solved-from-inside-a-cube.remedy/stated.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.21.2.23-solved-from-inside-a-cube.remedy/agree.antt"
            ),
        ],
        says: Admitted(5),
    },
    // ---- 14.5
    Fixture {
        name: "R.18.3-FaceNotMet-at-a-copy",
        files: &[
            include_str!("../../tests/fx/cubes/R.18.3-FaceNotMet-at-a-copy/Prelude.antt"),
            include_str!("../../tests/fx/cubes/R.18.3-FaceNotMet-at-a-copy/src.antt"),
        ],
        says: Refused("FaceNotMet"), // the real judge: BoundaryMismatch
    },
    Fixture {
        name: "R.21.2.12-later-argument-in-a-path-clause",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.21.2.12-later-argument-in-a-path-clause/Prelude.antt"
            ),
            include_str!("../../tests/fx/cubes/R.21.2.12-later-argument-in-a-path-clause/src.antt"),
        ],
        says: Refused("FaceNotMet"), // the real judge: BoundaryMismatch
    },
    Fixture {
        name: "R.21.2.12-later-argument-in-a-path-clause.remedy",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.21.2.12-later-argument-in-a-path-clause.remedy/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.21.2.12-later-argument-in-a-path-clause.remedy/src.antt"
            ),
        ],
        says: Admitted(0),
    },
    Fixture {
        name: "R.21.2.28-copy-split-beneath-a-cube",
        files: &[
            include_str!("../../tests/fx/cubes/R.21.2.28-copy-split-beneath-a-cube/Prelude.antt"),
            include_str!("../../tests/fx/cubes/R.21.2.28-copy-split-beneath-a-cube/src.antt"),
        ],
        says: Refused("FaceNotMet"), // the real judge: BoundaryMismatch
    },
    // ---- 14.6
    Fixture {
        name: "S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.h4-absurd-under-two-cubes",
        files: &[
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.h4-absurd-under-two-cubes/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.h4-absurd-under-two-cubes/src.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.h4-absurd-under-two-cubes/hand.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.h4-absurd-under-two-cubes/stated.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.h4-absurd-under-two-cubes/agree.antt"
            ),
        ],
        says: Admitted(9),
    },
    Fixture {
        name: "S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.mp-absurd-under-one-cube",
        files: &[
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.mp-absurd-under-one-cube/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.mp-absurd-under-one-cube/src.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.mp-absurd-under-one-cube/hand.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.mp-absurd-under-one-cube/stated.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b3-H4-hand-two-cubes-empty-nested-current-cubes.mp-absurd-under-one-cube/agree.antt"
            ),
        ],
        says: Admitted(5),
    },
    Fixture {
        name: "S.att-faces-b5-U4-hand-a-tree-with-no-live-leaf-into-the-cube",
        files: &[
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b5-U4-hand-a-tree-with-no-live-leaf-into-the-cube/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b5-U4-hand-a-tree-with-no-live-leaf-into-the-cube/src.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b5-U4-hand-a-tree-with-no-live-leaf-into-the-cube/hand.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b5-U4-hand-a-tree-with-no-live-leaf-into-the-cube/stated.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.att-faces-b5-U4-hand-a-tree-with-no-live-leaf-into-the-cube/agree.antt"
            ),
        ],
        says: Admitted(5),
    },
    Fixture {
        name: "S.st-faces-t3-H1-empty-later-argument-into-the-cubes-type",
        files: &[
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-H1-empty-later-argument-into-the-cubes-type/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-H1-empty-later-argument-into-the-cubes-type/src.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-H1-empty-later-argument-into-the-cubes-type/hand.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-H1-empty-later-argument-into-the-cubes-type/stated.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/S.st-faces-t3-H1-empty-later-argument-into-the-cubes-type/agree.antt"
            ),
        ],
        says: Admitted(5),
    },
    // ---- 14.7
    Fixture {
        name: "R.18.3-Stuck-NoStep-heads-at-a-path-type",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.18.3-Stuck-NoStep-heads-at-a-path-type/Prelude.antt"
            ),
            include_str!("../../tests/fx/cubes/R.18.3-Stuck-NoStep-heads-at-a-path-type/src.antt"),
        ],
        says: Refused("Stuck.NoStep"), // the real judge: IndexEquationNotSolved
    },
    Fixture {
        name: "R.18.3-Stuck-NoStep-heads-at-a-path-type.remedy",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.18.3-Stuck-NoStep-heads-at-a-path-type.remedy/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.18.3-Stuck-NoStep-heads-at-a-path-type.remedy/src.antt"
            ),
        ],
        says: Admitted(0),
    },
    // ---- 14.8
    Fixture {
        name: "S.att-rec-E2.hit-below-type-by-ind",
        files: &[
            include_str!("../../tests/fx/cubes/S.att-rec-E2.hit-below-type-by-ind/Prelude.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-E2.hit-below-type-by-ind/src.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-E2.hit-below-type-by-ind/hand.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-E2.hit-below-type-by-ind/stated.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-E2.hit-below-type-by-ind/agree.antt"),
        ],
        says: Admitted(7),
    },
    Fixture {
        name: "R.18.3-NoBelow-depth-two-at-a-path-type",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.18.3-NoBelow-depth-two-at-a-path-type/Prelude.antt"
            ),
            include_str!("../../tests/fx/cubes/R.18.3-NoBelow-depth-two-at-a-path-type/src.antt"),
        ],
        says: Refused("NoBelow"), // the real judge: NotStructural
    },
    // ---- 11.9.6 (ii)
    Fixture {
        name: "R.18.3-MutualBlock-at-a-higher-inductive-type",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.18.3-MutualBlock-at-a-higher-inductive-type/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.18.3-MutualBlock-at-a-higher-inductive-type/src.antt"
            ),
        ],
        says: Admitted(0),
    },
    // ---- 11.3's pool
    Fixture {
        name: "S.att-rec-U3c",
        files: &[
            include_str!("../../tests/fx/cubes/S.att-rec-U3c/Prelude.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-U3c/src.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-U3c/stated.antt"),
        ],
        says: Admitted(6),
    },
    Fixture {
        name: "S.att-rec-U5b",
        files: &[
            include_str!("../../tests/fx/cubes/S.att-rec-U5b/Prelude.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-U5b/src.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-U5b/stated.antt"),
        ],
        says: Admitted(6),
    },
    Fixture {
        name: "S.att-rec-K3a",
        files: &[
            include_str!("../../tests/fx/cubes/S.att-rec-K3a/Prelude.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-K3a/src.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-K3a/hand.antt"),
            include_str!("../../tests/fx/cubes/S.att-rec-K3a/stated.antt"),
        ],
        says: Admitted(8),
    },
    // ---- 11.5, 2
    Fixture {
        name: "R.21.2.10-call-varies-a-dimension",
        files: &[
            include_str!("../../tests/fx/cubes/R.21.2.10-call-varies-a-dimension/Prelude.antt"),
            include_str!("../../tests/fx/cubes/R.21.2.10-call-varies-a-dimension/src.antt"),
        ],
        says: Admitted(0),
    },
    Fixture {
        name: "R.21.2.10-call-varies-a-dimension.remedy",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.21.2.10-call-varies-a-dimension.remedy/Prelude.antt"
            ),
            include_str!("../../tests/fx/cubes/R.21.2.10-call-varies-a-dimension.remedy/src.antt"),
        ],
        says: Admitted(0),
    },
    Fixture {
        name: "R.21.2.10-index-draws-the-reach-across",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.21.2.10-index-draws-the-reach-across/Prelude.antt"
            ),
            include_str!("../../tests/fx/cubes/R.21.2.10-index-draws-the-reach-across/src.antt"),
        ],
        says: Admitted(0),
    },
    Fixture {
        name: "R.21.2.10-index-draws-the-reach-across.remedy",
        files: &[
            include_str!(
                "../../tests/fx/cubes/R.21.2.10-index-draws-the-reach-across.remedy/Prelude.antt"
            ),
            include_str!(
                "../../tests/fx/cubes/R.21.2.10-index-draws-the-reach-across.remedy/src.antt"
            ),
        ],
        says: Admitted(0),
    },
];
