// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The entries by which tactics match.

use super::bundles::Look;
use super::fit::{At, Fit};
use super::under::beneath;
use super::{Binds, Costly, Frame, HeldBack, LooksUp, Noted, Vars};
use crate::tc::Tc;
use antt_values::{Cx, Lenv, Set, Val, View};

/// The steps of a late look under a place's binders.
const A_PLACE: u64 = 100_000;

/// A term with its type, and a place with its type if that is known.
type Typed = ((Val, Val), (Val, Option<Val>));

#[derive(PartialEq)]
enum Fits {
    Yes,
    NotTheTerms,
    NotTheTypes,
}

impl Fit<'_> {
    /// The terms, their types, then each note's type against its variable's. Before a look-up the types may tell which instance is wanted.
    fn candidate(mut self, tc: &mut Tc, cx: Cx, ((p, ty), (t, its)): Typed, look: Look) -> Fits {
        let types = its.map(|its| (ty, its));
        let first = types.filter(|_| !look.in_brackets.is_empty());
        if first.is_some_and(|both| !self.types_match(tc, cx, both, look)) {
            return Fits::NotTheTypes;
        }
        if !self.whole(tc, cx, (p, t), look) {
            return Fits::NotTheTerms;
        }
        if types.is_some_and(|both| !self.types(tc, cx, both, look)) {
            return Fits::NotTheTypes;
        }
        let mut k = 0;
        while let Some(&note) = self.b.terms.get(k) {
            let both = self.types_of(tc, cx, note);
            if both.is_some_and(|both| !self.types(tc, cx, both, look)) {
                return Fits::NotTheTypes;
            }
            k += 1;
        }
        Fits::Yes
    }

    /// Two types, read for their notes alone.
    fn types_match(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val), look: Look) -> bool {
        let had = (self.b.unread, self.b.numeral);
        self.b.in_a_type = true;
        let yes = self.whole(tc, cx, both, look);
        (self.b.unread, self.b.numeral) = had;
        self.b.in_a_type = false;
        yes
    }

    /// The same; one in which nothing is sought may also fit by conversion.
    fn types(&mut self, tc: &mut Tc, cx: Cx, (ty, its): (Val, Val), look: Look) -> bool {
        self.types_match(tc, cx, (ty, its), look)
            || self.has_nothing_to_find(tc, ty) && tc.m.conv_ty(cx.depth as usize, ty, its)
    }
}

impl<'r> LooksUp<'r> {
    fn look(self, place: (Val, Option<Val>)) -> Look<'r> {
        let on = self.round != Some(true);
        Look {
            in_brackets: if on { self.in_brackets } else { &[] },
            in_a_round: self.round.is_some(),
            place,
        }
    }

    /// With no look-up.
    fn first_try(self, tc: &mut Tc, cx: Cx, vars: Vars, both: Typed) -> (Fits, Binds) {
        let mut b = Binds::default();
        let fit = Fit::new(vars, &mut b, true, self.fired);
        (fit.candidate(tc, cx, both, Look::default()), b)
    }

    /// With look-ups and late fits.
    fn second_try(
        self,
        tc: &mut Tc,
        cx: Cx,
        vars: Vars,
        both: Typed,
        applied: bool,
    ) -> Option<Binds> {
        let mut b = Binds::default();
        (b.late, b.applied.0) = (true, applied);
        let fit = Fit::new(vars, &mut b, true, self.fired);
        (fit.candidate(tc, cx, both, self.look(both.1)) == Fits::Yes).then_some(b)
    }

    /// [`Tc::instance`] with η, look-ups and `fired`. After a no that reports `may_fit_late` or an applied variable, `late` is asked; if it is on, the
    /// match is made again from the notes as they were handed in, with `late` and `applied.0` set, and `b` is what that leaves.
    pub fn instance(
        self,
        tc: &mut Tc,
        cx: Cx,
        vars: Vars,
        (p, t): (Val, Val),
        b: &mut Binds,
    ) -> bool {
        let given = b.clone();
        let look = self.look((t, None));
        if Fit::new(vars, b, true, self.fired).whole(tc, cx, (p, t), look) {
            return true;
        }
        if !((b.may_fit_late || b.applied.1) && self.late.is_none_or(HeldBack::asked)) {
            return false;
        }
        *b = given;
        (b.late, b.applied.0) = (true, true);
        Fit::new(vars, b, true, self.fired).whole(tc, cx, (p, t), look)
    }

    /// [`Tc::candidate`] with η and `fired`, at first with no look-up. After a no on the terms it tries again, with look-ups and `late` set: if a projection
    /// has missed, variables stand in brackets and [`Costly::AtInstances`] has not run out; or if a late fit or an applied variable was reported, and `self.late` is absent or on.
    pub fn candidate(
        self,
        tc: &mut Tc,
        cx: Cx,
        vars: Vars,
        pattern: (Val, Val),
        place: (Val, Option<Val>),
    ) -> Option<Binds> {
        let (fits, first) = self.first_try(tc, cx, vars, (pattern, place));
        if fits != Fits::NotTheTerms {
            return (fits == Fits::Yes).then_some(first);
        }
        let looks_up = !self.in_brackets.is_empty()
            && first.missed.projected
            && tc.is_still_paid(Costly::AtInstances);
        let late =
            || (first.may_fit_late || first.applied.1) && self.late.is_none_or(HeldBack::asked);
        (looks_up || late()).then_some(())?;
        self.second_try(
            tc,
            cx,
            vars,
            (pattern, place),
            self.late.is_none_or(|it| it.on),
        )
    }

    /// Like `candidate`, for callers that rank what they get: `late` in the result tells a fit by η or by the second try, which `self.late` does not gate.
    /// That try follows any eliminated variable, a missed projection that may be looked up, or an applied variable under `applied.0`.
    /// `applied.0` is given as in [`Binds::applied`]; `applied.1` is raised if the first try failed on the term and had met an applied variable.
    pub fn late_candidate(
        self,
        tc: &mut Tc,
        cx: Cx,
        vars: Vars,
        pattern: (Val, Val),
        place: (Val, Option<Val>),
        applied: &mut (bool, bool),
    ) -> Option<Binds> {
        let (fits, mut first) = self.first_try(tc, cx, vars, (pattern, place));
        if fits != Fits::NotTheTerms {
            first.late = first.shown_by_eta;
            return (fits == Fits::Yes).then_some(first);
        }
        applied.1 |= first.applied.1;
        let looks_up =
            first.missed.projected && !self.in_brackets.is_empty() && self.round != Some(true);
        (first.eliminated || looks_up || first.applied.1 && applied.0).then_some(())?;
        self.second_try(tc, cx, vars, (pattern, place), applied.0)
    }
}

impl Tc<'_, '_> {
    /// The first reading of pattern against place, with no η at records, no look-up and no `fired`. A yes is a proposal: the caller holds
    /// the notes to their types and converts. After a no, `b` may keep notes and reports from the attempt.
    pub fn instance(&mut self, cx: Cx, vars: Vars, (p, t): (Val, Val), b: &mut Binds) -> bool {
        Fit::new(vars, b, false, None).whole(self, cx, (p, t), Look::default())
    }

    /// The same with η at records.
    pub fn instance_by_eta(
        &mut self,
        cx: Cx,
        vars: Vars,
        (p, t): (Val, Val),
        b: &mut Binds,
    ) -> bool {
        Fit::new(vars, b, true, None).whole(self, cx, (p, t), Look::default())
    }

    /// From no notes: the terms are matched, then their types (if the place's is given), then each note's type against its variable's,
    /// notes that this brings included. `unread` and `numeral` in the result speak of the terms alone, and `in_a_type` is unset.
    pub fn candidate(
        &mut self,
        cx: Cx,
        vars: Vars,
        pattern: (Val, Val),
        place: (Val, Option<Val>),
    ) -> Option<Binds> {
        let mut b = Binds::default();
        let fit = Fit::new(vars, &mut b, false, None);
        (fit.candidate(self, cx, (pattern, place), Look::default()) == Fits::Yes).then_some(b)
    }

    /// The second reading, after a first one has said yes with `firm`, whose notes stand. It finds variables that show only under binders,
    /// among them functions applied to distinct bound variables. What it finds is provisional.
    pub fn beneath(&mut self, cx: Cx, vars: Vars, (p, t): (Val, Val), firm: &Binds) -> Noted {
        let p = firm
            .put_in
            .iter()
            .rfind(|it| it.0 == p)
            .map_or(p, |it| it.1);
        beneath(self, cx, vars, firm, |fit, tc| {
            fit.fit(tc, cx, (p, t), At::Unknown)
        })
        .0
    }

    /// [`Tc::beneath`], with the new notes appended to `b`. `Some`: whether there were any. `None`: a misfit, and `b` is unchanged.
    pub fn read_on(&mut self, cx: Cx, vars: Vars, both: (Val, Val), b: &mut Binds) -> Option<bool> {
        let (terms, levels, misfit) = self.beneath(cx, vars, both, b);
        (!misfit).then_some(())?;
        let any = !(terms.is_empty() && levels.is_empty());
        b.terms.extend(terms);
        b.levels.extend(levels);
        Some(any)
    }

    /// The same, giving up after 100,000 steps or at `b.give_up_at`, which is left as it was.
    pub fn read_a_place_on(
        &mut self,
        cx: Cx,
        vars: Vars,
        both: (Val, Val),
        b: &mut Binds,
    ) -> Option<bool> {
        let (outer, own) = (b.give_up_at, self.steps() + A_PLACE);
        b.give_up_at = Some(outer.map_or(own, |it| it.min(own)));
        let done = self.read_on(cx, vars, both, b);
        b.give_up_at = outer;
        done
    }

    /// [`Tc::read_a_place_on`] if `b.unread`; true just if that has added something.
    pub fn read_on_late(&mut self, cx: Cx, vars: Vars, both: (Val, Val), b: &mut Binds) -> bool {
        b.unread && self.read_a_place_on(cx, vars, both, b) == Some(true)
    }

    /// Whether `p` fits `t` or a part of `t` that survives all computation. `simp` asks, to see that an equation would fit its own result.
    pub fn holds_an_instance(&mut self, cx: Cx, vars: Vars, p: Val, t: Val) -> bool {
        let (mut work, mut seen) = (vec![(cx, t)], Set::default());
        while let Some((cx, t)) = work.pop() {
            let t = self.fold(t);
            if !seen.insert(t) {
                continue;
            }
            let mut b = Binds::default();
            if self.instance(cx, vars, (p, t), &mut b)
                && !b.numeral
                && !(b.unread && self.beneath(cx, vars, (p, t), &b).2)
            {
                return true;
            }
            let from = work.len();
            self.lasting_parts(cx, t, &mut work);
            work[from..].reverse();
        }
        false
    }

    /// The parts of a folded value that no computation throws away.
    fn lasting_parts(&mut self, cx: Cx, t: Val, into: &mut Vec<(Cx, Val)>) {
        // (a call with no body is as good as stuck)
        let bare = self.called(t).is_some_and(|d| {
            let head = self.head_of(t);
            let held = Lenv::of(self.m.part(head, 0)).held();
            self.m.body_text(d, held).is_none()
        });
        let (t, here) = (if bare { self.unfolding(t) } else { t }, |it| (cx, it));
        match self.m.view(t) {
            View::Con(_, parts) | View::Rec(_, parts) => into.extend(parts.iter().map(here)),
            View::Ext(..) => into.extend(
                self.ends(t)
                    .iter()
                    .flat_map(|&(a, b, ty)| [ty, a, b].map(here)),
            ),
            View::Pi(..) => {
                let dom = self.m.pi_dom(t);
                let dom = self.m.open(dom);
                let (inner, x) = self.m.assume(cx, dom);
                into.extend([(cx, dom), (inner, self.m.pi_cod(t, x))]);
            }
            View::RecTy(_, fields) => {
                let (mut cx, mut earlier) = (cx, Vec::new());
                for &field in fields {
                    let ty = self.m.eval_with(self.m.scope_of(t), &earlier, field);
                    into.push((cx, ty));
                    let (inner, x) = self.m.assume(cx, ty);
                    cx = inner;
                    earlier.push(x);
                }
            }
            _ if t.waits() => {}
            _ if t.stuck() => {
                let Some(s) = self.spine(t) else { return };
                let sealed = matches!(self.m.view(s.head), View::Rigid(d, ..) if self.is_sealed(d));
                if !sealed && s.frames.iter().all(|it| matches!(it, Frame::App(_))) {
                    into.extend(s.arguments().map(here));
                }
            }
            _ => into.extend(self.constant(t).iter().flat_map(|it| it.1.iter().map(here))),
        }
    }
}
