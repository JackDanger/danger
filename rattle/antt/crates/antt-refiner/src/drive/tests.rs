// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The last guards of a run: a rule that forgets a check is caught before the group is admitted.

#[allow(dead_code)]
#[path = "../../tests/common/mod.rs"]
mod common;

use super::*;
use crate::solver::NoCalls;
use antt_tree::syntax::{Tm as Text, TmId};
use common::T::{self, N};
use common::{HERE, World, app, pi};

fn with_nat() -> World {
    let mut w = World::new();
    let nat = w.data("Nat", &[("zero", N("Nat")), ("suc", on_nat())]);
    let made = w.run(&nat, &NoCalls).0;
    w.keep(&["Nat", "zero", "suc"], made);
    w
}

fn on_nat() -> T {
    pi([("", N("Nat"))], N("Nat"))
}

fn pred(w: &World) -> Tree {
    let clauses: [(&[T], T); 2] = [(&[N("zero")], N("zero")), (&[app("suc", [N("n")])], N("n"))];
    w.function("pred", &on_nat(), &clauses)
}

/// What the guards say after `work`.
fn after(w: &World, tree: &Tree, work: impl FnOnce(&mut El) -> Res) -> Res {
    let limits = Limits {
        steps: w.mode.steps,
        bytes: w.mode.bytes,
        floor: w.mode.floor,
    };
    values::Worker::new(&w.session).task(&Items(w), limits, |m| {
        let mut el = El::new(m, tree, w, &NoCalls, &w.mode, Default::default());
        el.begin_group();
        work(&mut el).expect("it is right");
        el.nothing_is_passed_over()
    })
}

fn whole(el: &mut El) -> Res {
    el.declaration(&mut Made::default())
}

fn refused(found: Res) -> (Kind, Place) {
    let no = found.expect_err("a guard refuses");
    (no.kind(), no.at)
}

#[test]
fn a_whole_run_passes() {
    let w = with_nat();
    assert_eq!(after(&w, &pred(&w), whole), Ok(()));
}

#[test]
fn dropped_text_that_was_not_asked_about_is_refused() {
    let w = with_nat();
    let owes = |el: &mut El| {
        whole(el)?;
        let (cx, zero) = (el.empty_cx(), el.m.level_nat(0));
        let universe = el.mk(values::Node::Type(zero));
        el.owe_type(cx, universe, HERE);
        Ok(())
    };
    assert_eq!(refused(after(&w, &pred(&w), owes)), (Kind::Internal, HERE));
}

#[test]
fn dropped_text_that_cannot_be_asked_about_is_refused() {
    let w = with_nat();
    let asks = |el: &mut El| {
        whole(el)?;
        let open = el.level_blank(HERE, antt_tree::finding::LevelOrigin::Written);
        let (cx, universe) = (el.empty_cx(), el.mk(values::Node::Type(open)));
        el.owe_type(cx, universe, HERE);
        assert_eq!(refused(el.ask_dropped()), (Kind::CannotInfer, HERE));
        Ok(())
    };
    _ = after(&w, &pred(&w), asks);
}

#[test]
fn a_clause_that_was_not_checked_is_refused() {
    let w = with_nat();
    let compiles = |el: &mut El| {
        let (cx, d) = (el.empty_cx(), el.tree.root());
        let DeclKind::Function { ty, .. } = el.tree[d].kind else {
            unreachable!("a function")
        };
        let ty = el.ty(cx, ty, false)?.0.tm;
        let ty = el.eval(cx, ty);
        el.body(cx, d, ty, "pred").map(drop)
    };
    assert_eq!(refused(after(&w, &pred(&w), compiles)).0, Kind::Internal);
}

#[test]
fn text_that_no_rule_has_read_is_refused() {
    let hole = Text::Hole {
        name: None,
        contents: None,
    };
    for unread in [Text::Refused(0), hole] {
        let w = with_nat();
        let mut tree = pred(&w);
        tree.add_tm(unread, HERE, Default::default());
        assert_eq!(refused(after(&w, &tree, whole)).1, HERE);
        let mut data = w.data("One", &[("one", N("One"))]);
        data.add_tm(unread, HERE, Default::default());
        for tree in [tree, data] {
            let made = w.run(&tree, &NoCalls).0;
            assert_eq!(made.stop.map(|no| no.at), Some(HERE));
            assert!(made.rows.iter().all(|it| it.kernel == Kernel::Unadmitted));
        }
    }
}

#[test]
fn a_term_whose_rule_has_not_ended_is_refused() {
    let w = with_nat();
    let tree = pred(&w);
    let names = |t: &TmId| matches!(tree[*t], Text::Var(_) | Text::Pi(..));
    for t in (0..tree.tms()).map(TmId::new).filter(names) {
        let forgets = |el: &mut El| whole(el).map(|()| el.mark_lost(t));
        assert_eq!(refused(after(&w, &tree, forgets)).0, Kind::Internal);
    }
}

#[test]
fn a_name_that_no_part_holds_is_refused() {
    let w = with_nat();
    let withdraws = |el: &mut El| whole(el).map(|()| el.items.mentioned = 0);
    assert_eq!(refused(after(&w, &pred(&w), withdraws)).0, Kind::Internal);
}

#[test]
fn a_reading_that_was_lost_stays_lost_when_another_is_passed_over() {
    let w = with_nat();
    let tree = pred(&w);
    let mut t = (0..tree.tms()).map(TmId::new);
    let t = t.rfind(|&t| matches!(tree[t], Text::Var(_)));
    let (t, rule) = (t.expect("a variable"), || crate::text::Rule::NeedsACall);
    let passes = |own: bool| {
        move |el: &mut El| {
            whole(el)?;
            let before = el.read.mark();
            el.mark_lost(t);
            let since = if own { before } else { el.read.mark() };
            el.pass_over_all(t, since, rule());
            Ok(())
        }
    };
    assert_eq!(after(&w, &tree, passes(true)), Ok(()));
    assert_eq!(refused(after(&w, &tree, passes(false))).0, Kind::Internal);
}

#[test]
fn telling_that_does_not_end_is_stopped() {
    let w = with_nat();
    let endless = |el: &mut El| {
        whole(el)?;
        let spent = el.m.meter.spent();
        let told = el.telling(|el| {
            loop {
                el.m.meter.walk(1 << 10)
            }
        });
        assert_eq!(told, Err(Stopped::Limit(values::Limit::Steps)));
        assert_eq!(el.m.meter.spent(), spent);
        Ok(())
    };
    assert_eq!(after(&w, &pred(&w), endless), Ok(()));
}
