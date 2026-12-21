// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two turns in which `rw` seeks a stuck term: where the text has it among a call's arguments, and then in what such calls open to.

use super::Turn;
use super::term::Term;
use crate::calls::{Passed, Shown};
use crate::walk::{Is, Place, Walk};
use crate::{Res, Tc};
use antt_values::moved::{Puts, Reach};
use antt_values::{Binder, Cx, Kind, Lenv, Map, Ren, Set, Tag, Tm, Val, View};

#[derive(Default)]
pub(super) struct Turns {
    turn: Option<Turn>,
    /// In the first turn: the place lies in the arguments of a call that may stay. In the second: beneath a call that was opened.
    within: bool,
    pub by_arguments: bool,
    /// the motive's variable, and whether a value names it
    variable: Puts,
    reach: Reach,
    names: Map<Val, bool>,
    /// pairs that were found to be written alike
    alike: Set<(Val, Val)>,
}

impl Turns {
    /// `x`: the motive's variable.
    pub fn new(tc: &mut Tc, turn: Option<Turn>, x: Val) -> Turns {
        let mut variable = Puts::default();
        variable.add(tc.m, x, x);
        Turns {
            turn,
            variable,
            ..Turns::default()
        }
    }

    /// What a visit depends on beside its value, type and face.
    pub fn mark(&self) -> bool {
        self.within
    }

    pub fn reads_as_written(&self) -> bool {
        self.within && self.turn == Some(Turn::First)
    }

    /// In the second turn: a value that does not name the motive's variable holds no call that the first turn left folded.
    pub fn passes_by(&mut self, tc: &mut Tc, v: Val) -> bool {
        if self.within || self.turn != Some(Turn::Second) {
            return false;
        }
        let (variable, reach) = (&self.variable, &mut self.reach);
        let names = || tc.m.names_one_of(v, variable, reach, &mut Set::default());
        !*self.names.entry(v).or_insert_with(names)
    }
}

/// The visit of a value that is new to the walk: the place itself, then what the turn makes of the calls on its way.
pub(super) fn anew(w: &mut Walk<Term>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    tc.m.meter.probe();
    let turns = &w.s.turns;
    if turns.within || !matches!(turns.turn, Some(Turn::First | Turn::Second)) {
        return w.anew(tc, p, v);
    }
    if let Some(new) = w.asks(tc, p, v, Is::Whole)? {
        return Ok(Some(new));
    }
    let shown = tc.read(v, w.reading);
    if w.s.turns.turn == Some(Turn::Second) {
        w.s.turns.within = shown.opened;
        let new = w.inside_of(tc, p, v);
        w.s.turns.within = false;
        return new;
    }
    // (restricted to a face, the term need not be stuck any more)
    let a = tc.m.force(w.s.a);
    if !a.stuck() {
        return w.inside_of(tc, p, v);
    }
    match in_arguments(w, tc, p, v, &shown)? {
        None => w.inside_of(tc, p, v),
        new => Ok(new),
    }
}

/// The first call on the way that may stay and has the term in its arguments, with those rewritten. A call may stay if it opens by a clause,
/// or if the value is blocked: else it may have dropped the argument.
#[inline(never)]
fn in_arguments(
    w: &mut Walk<Term>,
    tc: &mut Tc,
    p: &Place,
    v: Val,
    shown: &Shown,
) -> Res<Option<Tm>> {
    tc.m.meter.probe();
    let mut blocked = None;
    for &Passed {
        call,
        by_a_clause,
        through,
    } in &*shown.passed
    {
        if !by_a_clause && !*blocked.get_or_insert_with(|| is_blocked(tc, v)) {
            continue;
        }
        let before = (w.untyped, w.marks, w.skipped.len());
        w.through.push((shown.through.clone(), through));
        let outer = w.opened;
        (w.s.turns.within, w.opened) = (true, outer || call != v);
        let it = tc.as_written(call);
        let new = w.parts(tc, p, &it)?;
        (w.s.turns.within, w.opened) = (false, outer);
        w.through.pop();
        if new.is_some() {
            w.s.turns.by_arguments = true;
            for &d in &shown.through[..through] {
                if !w.exposed.contains(&d) {
                    w.exposed.push(d);
                }
            }
            return Ok(new);
        }
        // (a try that found nothing reports nothing)
        (w.untyped, w.marks) = (before.0, before.1);
        w.skipped.truncate(before.2);
    }
    Ok(None)
}

/// It computes to a function, or to something stuck under an eliminator.
fn is_blocked(tc: &mut Tc, v: Val) -> bool {
    let end = tc.m.force(v);
    tc.is_a_function(end) || end.stuck() && tc.m.is_eliminated(end)
}

/// The two values agree form by form, with their calls left folded.
pub(super) fn are_written_alike(w: &mut Walk<Term>, tc: &mut Tc, cx: Cx, a: Val, b: Val) -> bool {
    tc.m.meter.probe();
    let [a, b] = [a, b].map(|it| tc.as_written(it).v);
    if a == b || w.s.turns.alike.contains(&(a, b)) {
        return true;
    }
    let (Some(kind), Some(other)) = (tc.m.kind_of(a), tc.m.kind_of(b)) else {
        let both = a.as_universe().zip(b.as_universe());
        return both.is_some_and(|(k, l)| tc.m.solved_level(k) == tc.m.solved_level(l));
    };
    tc.m.deeper();
    tc.spend(1);
    let alike = match kind {
        _ if kind != other => false,
        Kind::Var => tc.m.aux(a) == tc.m.aux(b),
        Kind::Big | Kind::Str => tc.m.same_literal(a, b),
        Kind::Pi => {
            let [dom, other] = [a, b].map(|it| tc.m.pi_dom(it));
            let dom = tc.m.open(dom);
            !matches!(tc.m.view(dom), View::ProofSort(_))
                && are_written_alike(w, tc, cx, dom, other)
                && {
                    let (cx, x) = tc.m.assume(cx, dom);
                    let [s, t] = [a, b].map(|it| tc.m.pi_cod(it, x));
                    are_written_alike(w, tc, cx, s, t)
                }
        }
        Kind::Clo => {
            let of = match [a, b].map(|it| tc.m.view(it)) {
                [View::Lam(Binder::Term, _), View::Lam(Binder::Term, _)] => Val::NONE,
                [View::Lam(Binder::Cof, _), View::Lam(Binder::Cof, _)] => Val::COF_SORT,
                [View::Lam(Binder::Dim, _), View::Lam(Binder::Dim, _)] => Val::INTERVAL,
                _ => return false,
            };
            let (cx, x) = tc.m.assume(cx, of);
            let [s, t] = [a, b].map(|it| tc.m.app(it, x));
            are_written_alike(w, tc, cx, s, t)
        }
        Kind::Cases => {
            let [s, t] = [a, b].map(|it| tc.m.elim_part(it, None));
            are_written_alike(w, tc, cx, s, t)
        }
        Kind::Thunk | Kind::Unmet | Kind::Delay => false,
        // (their parts cannot be computed apart from their binders and faces, so the terms are compared)
        Kind::RecTy
        | Kind::Ext
        | Kind::DimClo
        | Kind::Native
        | Kind::StuckHCom
        | Kind::FHCom
        | Kind::HComType
        | Kind::Sub
        | Kind::Cap
        | Kind::Box
        | Kind::V
        | Kind::VIn
        | Kind::VProj => {
            let [s, t] = [a, b].map(|it| tc.m.read(&Ren::own(cx), it).ok());
            s.zip(t).is_some_and(|(s, t)| w.written.alike(tc, s, t))
        }
        _ => {
            let (xs, ys, from) = (tc.m.parts(a), tc.m.parts(b), usize::from(tc.m.has_lenv(a)));
            let levels = |tc: &mut Tc, it| tc.m.solved_levels(Lenv::of(it).levels());
            let named = kind != Kind::ExtLam && kind.tag() != Tag::Cell;
            (!named || tc.m.aux(a) == tc.m.aux(b))
                && xs.len() == ys.len()
                && (from == 0 || levels(tc, xs.get(0)) == levels(tc, ys.get(0)))
                && (xs.from(from).iter().zip(ys.from(from).iter()))
                    .all(|(x, y)| are_written_alike(w, tc, cx, x, y))
        }
    };
    if alike {
        w.s.turns.alike.insert((a, b));
    }
    alike
}
