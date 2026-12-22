// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable under frames: projected, eliminated or applied.

use super::fit::Fit;
use super::under::beneath;
use super::{Frame, Spine, Var, Way};
use crate::tc::Tc;
use antt_values::{Cx, DefId, Kind, Val, View};
use std::mem::replace;

impl Fit<'_> {
    /// In a type only a projection is read, and under binders an application.
    pub fn framed(&mut self, tc: &mut Tc, cx: Cx, var: Var, s: &Spine, t: Val) -> bool {
        let frames = &s.frames[var.own as usize..];
        self.kept.looks += 1;
        let reports = !(self.b.in_a_type || self.b.by_normal_forms);
        // (also where a variable with frames fits anything: the test may ask for the last try)
        let chance = matches!(frames[0], Frame::Elim(_))
            && reports
            && has_a_chance(
                tc,
                (frames, self.came_by.as_deref()),
                (t, self.followed == t),
            );
        if let Some(wild) = &mut self.wild {
            wild.push((var.key, t));
            return true;
        }
        let b = &mut *self.b;
        match frames[0] {
            Frame::Proj(_) => {
                let had = (b.missed.projected, replace(&mut self.missed_around, true));
                let yes = self.takes_the_front(tc, cx, var, s, t);
                (self.b.missed.projected, self.missed_around) = had;
                if !yes {
                    self.misses(tc, var.key);
                }
                yes
            }
            Frame::App(_) if self.under.is_some() => self.applied_under(tc, cx, var, s, t),
            _ if b.in_a_type => true,
            _ if b.by_normal_forms => self.takes_the_front(tc, cx, var, s, t),
            Frame::Elim(_) => {
                b.eliminated = true;
                b.may_fit_late |= chance;
                self.b.late && self.takes_the_front(tc, cx, var, s, t)
            }
            Frame::App(_) if self.vars.sides => false,
            Frame::App(_) => {
                b.applied.1 = true;
                b.missed.lasting |= b.applied.0;
                false
            }
            Frame::ExtApp(_) => false,
        }
    }

    /// The frames on the variable have to fit the last frames of a stuck place, and the variable stands for what lies before these.
    pub fn takes_the_front(&mut self, tc: &mut Tc, cx: Cx, var: Var, s: &Spine, t: Val) -> bool {
        let (had, from) = (self.b.of(var.key).is_some(), var.own as usize);
        let projected = matches!(s.frames[from], Frame::Proj(_));
        let named = projected && !self.b.by_normal_forms;
        let Some((its, front)) = self.front(tc, t, s.frames.len() - from, named) else {
            return false;
        };
        if !self.frames(tc, cx, (s, from), (&its, front)) {
            return false;
        }
        // (a late fit at an eliminator has to bear a reading of the cases under their binders)
        let is_late = matches!(s.frames[from], Frame::Elim(_)) && !self.b.by_normal_forms;
        if is_late && self.under.is_none() {
            let cases = |fit: &mut Fit, tc: &mut Tc| fit.frames(tc, cx, (s, from), (&its, front));
            let ((.., misfit), yes) = beneath(tc, cx, self.vars, self.b, cases);
            if misfit || !yes {
                return false;
            }
        }
        let front = tc.cut(&its, front);
        if self.under.is_some() {
            return self.alone_under(tc, cx, var, front);
        }
        if had {
            return true;
        }
        if of_two_records(tc, var.ty, front) {
            return false;
        }
        self.b.terms.push((var.key, front));
        true
    }

    /// The spine of the place's head form, if that is stuck with `n` frames or more, and how many are left before these.
    /// `named`: only on a variable or a sealed constant.
    pub fn front(&mut self, tc: &mut Tc, t: Val, n: usize, named: bool) -> Option<(Spine, usize)> {
        let t = tc.m.force(t);
        (tc.is_stuck(t) && !tc.undetermined(t)).then_some(())?;
        let its = tc.spine(t)?;
        let has_a_name = match tc.m.view(its.head) {
            View::Var(_) => true,
            View::Rigid(d, ..) => tc.is_sealed(d),
            _ => false,
        };
        let front = its.frames.len().checked_sub(n)?;
        (has_a_name || !named).then_some((its, front))
    }
}

/// Whether a late fit may come about: the eliminator on the variable and the one that faces it may stem from one text. A place that has a
/// definition at its head is looked into only if it is the last that the match has followed to its end; else it has its chance unseen.
fn has_a_chance(
    tc: &mut Tc,
    (frames, came_by): (&[Frame], Option<&Way>),
    (t, followed): (Val, bool),
) -> bool {
    let head = tc.head_of(t);
    if !followed && matches!(tc.m.view(head), View::Call(..) | View::Rigid(..)) {
        return true;
    }
    let (to, known) = (tc.way(t, 0), tc.m.force(t));
    let Some(its) = tc.spine(known).filter(|_| tc.is_stuck(known)) else {
        return false;
    };
    let facing = (its.frames.len().checked_sub(frames.len())).map(|k| its.frames[k]);
    let (Frame::Elim(ours), Some(Frame::Elim(e))) = (frames[0], facing) else {
        return false;
    };
    let last = |way: &Way, tc: &Tc, k| Some(DefId(tc.m.aux(way.calls.iter().nth_back(k)?.0)));
    let (from, to) = (
        |tc: &Tc, k| last(came_by?, tc, k),
        |tc: &Tc, k| last(&to, tc, k),
    );
    tc.of_one_code((ours, &from), (e, &to))
}

/// The variable's type and the value's are two different declared record types.
fn of_two_records(tc: &mut Tc, ty: Val, v: Val) -> bool {
    let declared = |tc: &mut Tc, ty| {
        let ty = tc.m.force(ty);
        (tc.m.kind_of(ty) == Some(Kind::Record)).then(|| tc.m.aux(ty))
    };
    let its = tc.own_type(v).and_then(|ty| declared(tc, ty));
    its.is_some_and(|its| declared(tc, ty).is_some_and(|ours| ours != its))
}
