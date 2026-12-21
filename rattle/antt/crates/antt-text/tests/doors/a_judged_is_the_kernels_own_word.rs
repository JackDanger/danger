// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Globals::judge`, `Statement` and `Judged` as a Rust caller outside the crate meets them:
//! the three answers of each statement, what a `Judged` says, and how a broken
//! precondition is refused. That no other code makes a `Judged` is held by a doctest at the type.

use crate::common;
use crate::judged::{Decides, judged};

use antt_terms::globals::{Judged, Statement, TaskCost};
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_terms::{ErrorKind, Globals};
use common::print::Printer;
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// `Two` with its constructors `a` and `b`, and `Type 0`.
struct Cast {
    two: TmId,
    a: TmId,
    b: TmId,
    type0: TmId,
}

fn cast(g: &mut Globals) -> Cast {
    let data = two(g);
    let ts = g.terms();
    Cast {
        two: sort(ts, data, &[], &[]),
        a: point(ts, data, 0, &[]),
        b: point(ts, data, 1, &[]),
        type0: universe(ts, zero()),
    }
}

/// `Ok(true)` for a `Judged`, `Ok(false)` for none, the kind of a refusal.
fn answer(g: &Globals, levels: &[&str], s: Statement) -> Result<bool, ErrorKind> {
    g.judge(levels, s).map(|j| j.is_some()).map_err(|e| e.kind)
}

fn yes(g: &Globals, levels: &[&str], s: Statement) -> Judged {
    g.judge(levels, s).expect("accepted").expect("a yes")
}

#[test]
fn each_statement_has_its_yes_its_refusal_and_an_equality_its_no() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let Cast { two, a, b, type0 } = cast(&mut g);
    use ErrorKind::{CannotInfer, TypeMismatch};
    for (s, expected) in [
        (Statement::Holds { ty: two, tm: a }, Ok(true)),
        (Statement::Holds { ty: type0, tm: two }, Ok(true)),
        (
            Statement::Holds {
                ty: type0,
                tm: type0,
            },
            Err(TypeMismatch),
        ),
        (Statement::Holds { ty: a, tm: a }, Err(CannotInfer)),
        (Statement::Equal { ty: two, a, b: a }, Ok(true)),
        (Statement::Equal { ty: two, a, b }, Ok(false)),
        (
            Statement::Equal {
                ty: type0,
                a: two,
                b: type0,
            },
            Err(TypeMismatch),
        ),
        (
            Statement::Equal {
                ty: type0,
                a: type0,
                b: two,
            },
            Err(TypeMismatch),
        ),
        (Statement::EqualTypes { a: two, b: two }, Ok(true)),
        (Statement::EqualTypes { a: two, b: type0 }, Ok(false)),
        (Statement::EqualTypes { a: two, b: a }, Err(CannotInfer)),
        (Statement::EqualTypes { a, b: two }, Err(CannotInfer)),
    ] {
        assert_eq!(answer(&g, &[], s), expected, "{s:?}");
    }
}

#[test]
fn a_judged_says_what_was_asked() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let Cast { two, a, type0, .. } = cast(&mut g);
    // (two handles for each side, so that a statement with its sides swapped is another)
    let (ascribed_a, ascribed_two) = (
        g.terms().add(Tm::The(two, a)),
        g.terms().add(Tm::The(type0, two)),
    );
    for s in [
        Statement::Holds { ty: two, tm: a },
        Statement::Equal {
            ty: two,
            a,
            b: ascribed_a,
        },
        Statement::EqualTypes {
            a: two,
            b: ascribed_two,
        },
    ] {
        let j = yes(&g, &["u", "v"], s);
        assert_eq!(j.statement(), s);
        let names: Vec<&str> = j.level_params().iter().map(|n| &**n).collect();
        assert_eq!(names, ["u", "v"]);
        assert_eq!(j.clone().statement(), s);
    }
}

/// `name := body : ty`, admitted, and the term that names it.
fn defined(g: &mut Globals, name: &str, ty: TmId, body: TmId) -> (DefId, TmId) {
    let d = g.add_definition(name, &[], ty, body).expect("admitted");
    (d, g.terms().add(Tm::Def(d, levels(g.terms(), &[]))))
}

/// A `Judged` lists what its task read of admitted items, as an admitted item's trace does: here the body that the comparison looked
/// through. A statement that names no definition reads none.
#[test]
fn a_judged_says_what_its_task_read() {
    use antt_terms::trace::ReadKind;
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let Cast { two, a, .. } = cast(&mut g);
    let (_, d) = defined(&mut g, "d", two, a);
    let bodies = |j: &Judged| -> Vec<String> {
        (j.reads().reads.iter())
            .filter(|r| r.kind == ReadKind::Body)
            .map(|r| g.items().name_of(r.item()).expect("held").to_string())
            .collect()
    };
    let through = yes(
        &g,
        &[],
        Statement::Equal {
            ty: two,
            a: d,
            b: a,
        },
    );
    assert_eq!(bodies(&through), ["d"]);
    let beside = yes(&g, &[], Statement::Equal { ty: two, a, b: a });
    assert!(bodies(&beside).is_empty());
}

/// The list that `judge_with` takes says which of two different definitions conversion looks through first. It moves what the comparison
/// costs: `alias` is `old` by definition, and looked through first, as the later admitted, it meets `old` by name. It moves no answer.
#[test]
fn the_list_moves_steps_and_no_answer() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let Cast { two, a, b, .. } = cast(&mut g);
    let (old_id, old) = defined(&mut g, "old", two, a);
    let (alias_id, alias) = defined(&mut g, "alias", two, old);
    let (other_id, other) = defined(&mut g, "other", two, b);
    let ask = |first: &[DefId], l: TmId, r: TmId| {
        let mut cost = TaskCost::default();
        let s = Statement::Equal {
            ty: two,
            a: l,
            b: r,
        };
        let said = g.judge_with(&mut cost, first, &[], s).expect("well typed");
        (said.is_some(), cost.steps)
    };
    let lists: [&[DefId]; 5] = [
        &[],
        &[old_id],
        &[alias_id],
        &[other_id, old_id],
        &[alias_id, other_id, old_id],
    ];
    for first in lists {
        for (l, r, equal) in [
            (old, alias, true),
            (alias, old, true),
            (old, other, false),
            (other, alias, false),
        ] {
            assert_eq!(ask(first, l, r).0, equal, "{first:?}");
        }
    }
    assert_eq!(ask(&[], old, alias), ask(&[alias_id], old, alias));
    let plain = ask(&[], old, alias);
    assert!(plain.1 < ask(&[old_id], old, alias).1);
    // the list is its own task's: the next question, asked with none, costs what it cost before
    assert_eq!(ask(&[], old, alias), plain);
}

/// A level parameter is in scope by its position among the question's. The names play no part.
#[test]
fn a_statement_stands_under_the_questions_level_parameters() {
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let ts = g.terms();
    let ty = |param: u32, plus: u32| universe(ts, Level::param(LevelParam(param), plus));
    let in_the_next = |param| Statement::Holds {
        ty: ty(param, 1),
        tm: ty(param, 0),
    };
    let first_and_second = Statement::EqualTypes {
        a: ty(0, 0),
        b: ty(1, 0),
    };
    use ErrorKind::{LevelScope, TypeMismatch};
    for (levels, s, expected) in [
        (&[][..], in_the_next(0), Err(LevelScope)),
        (&["u"], in_the_next(0), Ok(true)),
        (&["u"], in_the_next(1), Err(LevelScope)),
        (&["u", "v"], in_the_next(1), Ok(true)),
        (
            &["u"],
            Statement::Holds {
                ty: ty(0, 0),
                tm: ty(0, 0),
            },
            Err(TypeMismatch),
        ),
        (
            &["u"],
            Statement::EqualTypes {
                a: ty(0, 0),
                b: ty(0, 0),
            },
            Ok(true),
        ),
        (&["u"], first_and_second, Err(LevelScope)),
        (&["u", "v"], first_and_second, Ok(false)),
        (&["u", "u"], first_and_second, Ok(false)),
        (
            &["u", "u"],
            Statement::Holds {
                ty: ty(1, 1),
                tm: ty(0, 0),
            },
            Err(TypeMismatch),
        ),
    ] {
        assert_eq!(answer(&g, levels, s), expected, "{s:?} under {levels:?}");
    }
}

#[test]
fn a_judged_is_of_the_session_that_judged_it_and_of_no_other() {
    fn crosses_threads<T: Send + Sync + Clone + 'static>(_: &T) {}
    let (mut g1, mut g2) = (
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
    );
    let (_, Cast { two, a, .. }) = (cast(&mut g1), cast(&mut g2));
    let j = yes(&g2, &[], Statement::Holds { ty: two, tm: a });
    crosses_threads(&j);
    assert!(
        j.is_of(&g2) && !j.is_of(&g1),
        "a second session with the same handles"
    );
    std::mem::swap(&mut g1, &mut g2);
    assert!(
        j.is_of(&g1) && !j.is_of(&g2),
        "it goes with the session, not with the variable"
    );
    drop((g1, g2));
    // (the `Judged` holds a share of its session's identity, so that is not given out again)
    assert!((0..100).all(|_| !j.is_of(&judged(Globals::on(antt_terms::StackBudget::UNLIMITED)))));
    let elsewhere = std::thread::spawn(move || {
        j.is_of(&judged(Globals::on(antt_terms::StackBudget::UNLIMITED)))
    });
    assert!(!elsewhere.join().expect("the thread"));
}

/// The words of the panic in which `f` ends.
fn panics_saying<T>(f: impl FnOnce() -> T) -> String {
    let Err(payload) = catch_unwind(AssertUnwindSafe(f)) else {
        return "(no panic)".to_string();
    };
    let words = payload.downcast_ref::<String>().cloned();
    let words = words.or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_string()));
    words.unwrap_or_else(|| "(a payload that is no string)".to_string())
}

#[test]
fn a_scratch_handle_is_refused_in_every_place_of_a_statement() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let Cast { two, a, type0, .. } = cast(&mut g);
    let ts = g.terms();
    let region = ts.scratch();
    let (s_two, s_a) = (ts.add(Tm::The(type0, two)), ts.add(Tm::The(two, a)));
    assert!(s_two.is_scratch() && s_a.is_scratch() && !two.is_scratch() && !a.is_scratch());
    let with_one = [
        Statement::Holds { ty: s_two, tm: a },
        Statement::Holds { ty: two, tm: s_a },
        Statement::Equal { ty: s_two, a, b: a },
        Statement::Equal {
            ty: two,
            a: s_a,
            b: a,
        },
        Statement::Equal { ty: two, a, b: s_a },
        Statement::EqualTypes { a: s_two, b: two },
        Statement::EqualTypes { a: two, b: s_two },
    ];
    let refused = |when: &str| {
        for s in with_one {
            let words = panics_saying(|| g.judge(&[], s));
            assert!(
                words.contains("Globals::judge: a term of the statement is a SCRATCH handle"),
                "{when}, {s:?}: {words}"
            );
        }
    };
    refused("the region open");
    region.seal();
    refused("the region sealed");
    drop(region);
    refused("the region dropped");
}

/// A handle past the end of the arena, here one of a larger session: the arena's own refusal.
#[test]
fn a_handle_that_names_nothing_is_refused() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let Cast { two, a, .. } = cast(&mut g);
    let larger = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let far = (0..100_000).fold(larger.terms().add(Tm::I0), |t, _| {
        larger.terms().add(Tm::InS(t))
    });
    for s in [
        Statement::Holds { ty: far, tm: a },
        Statement::Holds { ty: two, tm: far },
        Statement::Equal { ty: two, a, b: far },
        Statement::EqualTypes { a: two, b: far },
    ] {
        let words = panics_saying(|| g.judge(&[], s));
        assert!(
            words.contains("of the session's final table of terms"),
            "{s:?}: {words}"
        );
    }
    assert_eq!(
        answer(&g, &[], Statement::Holds { ty: two, tm: a }),
        Ok(true),
        "afterward"
    );
}

fn two_as_empty(name: &str) -> std::borrow::Cow<'_, str> {
    if name == "Two" {
        "Empty".into()
    } else {
        name.into()
    }
}

/// Why the documentation says to compare handles: the caller sets how the session's names are
/// written, also after the yes, and the session, its trust report and the statement stay as they were.
#[test]
fn what_is_printed_from_a_statement_is_not_the_kernels_word() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let Cast { two, a, .. } = cast(&mut g);
    let asked = Statement::Holds { ty: two, tm: a };
    let j = yes(&g, &[], asked);
    assert_eq!(
        Printer::of(&g, antt_terms::StackBudget::UNLIMITED).term(&[], two),
        "Two"
    );
    let g = g.writing_names(two_as_empty);
    assert!(j.is_of(&g) && g.trust_report().is_clean_under::<Decides>() && j.statement() == asked);
    assert_eq!(
        Printer::of(&g, antt_terms::StackBudget::UNLIMITED).term(&[], two),
        "Empty"
    );
}
