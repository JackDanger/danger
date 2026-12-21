// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Text of a call that goes into no term: it is read to its end and put to the kernel.

use crate::call::Infers;
use crate::task::{Arg, Met, Reading};
use crate::wait::{Ending, Ends, Mark, On, Origin, Role};
use crate::{Cx, El, Out, Res};
use antt_tree::call::Reads;
use antt_tree::finding::BlankOrigin;
use antt_tree::syntax::{Tm as Text, TmId};
use antt_values::{BlankId, Name, Tm, Val};
use std::mem::take;

/// Texts, each with its term and type.
type Typed = Vec<(TmId, [Tm; 2])>;

impl El<'_, '_> {
    /// A placeholder for the text, which nothing will fill.
    pub fn for_no_term(&mut self, cx: Cx, e: TmId, ty: Val) -> Out {
        let (what, role) = (BlankOrigin::StandIn, Role::StandIn);
        let (b, out) = self.blank(cx, ty, self.tree.at(e), what, role);
        self.tasks.in_vain.insert(b, false);
        out
    }

    /// Whether the terms name what stands for a term that will not come.
    pub fn holds_a_call_with_no_term(&mut self, terms: &[Tm]) -> bool {
        let mut open = Vec::new();
        if !self.tasks.in_vain.is_empty() {
            terms.iter().for_each(|&t| self.all_open(t, &mut open));
        }
        let never = |b| self.tasks.in_vain.contains_key(&b) && self.role(b) == Role::StandIn;
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if never(b)))
    }

    /// A part of the term still waits to be built or let through.
    pub fn lacks_a_term(&mut self, t: Tm) -> bool {
        let mut open = Vec::new();
        self.all_open(t, &mut open);
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if self.will_be_filled(b)))
    }

    /// A check in the text, or a part of its terms, is undecided, though it needs no term that is missing.
    pub fn waits_for_no_call(&mut self, text: TmId, terms: &[Tm]) -> bool {
        let mut open = Vec::new();
        terms.iter().for_each(|&t| self.all_open(t, &mut open));
        let may_come = |on| !self.hangs_on_no_term(on) && !self.waits_in_vain(on, None, None);
        let waits = |b| {
            self.role(b) == Role::StandIn && (self.waits_for(b).into_iter().flatten()).any(may_come)
        };
        let mut all = self.still_waiting(Mark::default()).into_iter();
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if waits(b)))
            || all.any(|(.., on, (_, its))| {
                its.is_some_and(|t| self.holds_text(text, t) && !self.holds_a_refused_call(t))
                    && !on.into_iter().any(|on| self.hangs_on_no_term(on))
            })
    }

    fn holds_a_refused_call(&self, text: TmId) -> bool {
        (self.tasks.passed.iter()).any(|it| self.holds_text(text, it.met.e))
    }

    /// The placeholder for an inner call, under all its text, which is still checked. `refused`: its no was passed, or it lacks a term; else its
    /// goal never came.
    pub(in crate::task) fn not_made(&mut self, met: &Met, ty: Val, refused: bool) -> Res<Out> {
        // (the last no that was passed is its own)
        let ran = (self.tasks.passed.last()).is_some_and(|it| it.met.e == met.e);
        let tactic = met.tactic(self);
        let by_types = tactic.by_hypotheses && tactic.reads == Reads::Applied;
        let lacks_its_goal = refused && self.goal_is_open(met);
        let since = self.mark();
        self.readings_end(met, lacks_its_goal && by_types)?;
        if let Some(begun) = self.has_ended(met.cx).filter(|_| lacks_its_goal) {
            let mut open = Vec::new();
            self.open_as_read(met.cx, ty, &mut open);
            for on in open {
                if let (On::Blank(b), false) = (on, self.is_older(begun, on)) {
                    self.tasks.in_vain.entry(b).or_insert(true);
                }
            }
        }
        let settled = ran && self.are_functions_of_their_blanks(met);
        if let Some(k) = self.lists_around(met.cx) {
            self.tasks.lists[k].unsettled |= !settled;
        }
        let mut all = self.over_their_own(met, since)?;
        all.extend(self.read_what_is_left(met)?);
        let all = all.into_iter().map(|it| it.1);
        let all = Vec::from_iter(all.filter(|it| self.m.terms.var(it[0]).is_none()));
        let tm = self.for_no_term(met.cx, met.e, ty).tm;
        let tm = self.under_lets(met.cx, Name(0), &all, false, tm);
        Ok(Out::term(tm))
    }

    pub(super) fn are_functions_of_their_blanks(&mut self, met: &Met) -> bool {
        (met.entries()).all(|it| self.hinders_binding(met, it, true).is_none())
    }

    /// The last terms, and the entries of a tactic that reads on demand.
    fn read_what_is_left(&mut self, met: &Met) -> Res<Typed> {
        let mut read = Vec::new();
        for text in self.read_on_demand(met) {
            if let Text::Call(_) | Text::Blank = self.tree[text] {
                let inside = self.inside_a_call(met.cx);
                let ty = self.type_of_a_call(inside, text, met.call);
                let tm = self.check_part(inside, text, ty)?;
                read.push((text, [tm, self.quote(met.cx, ty)]));
            } else if self.infers(text) == Infers::No && !self.has_a_hole(text) {
                self.leave_undone(met.cx, text, false)?;
            } else {
                let it = self.reading(met.cx, text, Some(Reads::Applied), false)?;
                read.push((text, [it.tm, self.quote(met.cx, it.ty)]));
            }
        }
        Ok(read)
    }

    /// `by_its_goal`: what waits in an entry waits for the goal.
    pub(super) fn readings_end(&mut self, met: &Met, by_its_goal: bool) -> Res {
        for it in met.entries() {
            if by_its_goal && self.give_up_all_in(it) {
                self.leave_undone(met.cx, it.text, false)?;
                continue;
            }
            self.give_up_what_waits_in_vain(it)?;
            let marks = [it.from, it.to, self.mark()];
            self.horizon_between(marks, Ends::AnEntry(Ending::Dropped))?;
            self.give_up_what_waits_in_vain(it)?;
            self.take_its_calls_as_written(it)?;
        }
        Ok(())
    }

    /// What stands in the entry for work that waits.
    fn waiting_in(&self, it: &Reading) -> Vec<BlankId> {
        let all = (it.from.blanks..self.mark().blanks).map(BlankId);
        let stands = |&b: &BlankId| self.is_open(b) && self.role(b) == Role::StandIn;
        Vec::from_iter(
            all.filter(stands)
                .filter(|&b| self.will_be_filled(b) && self.made_in(it.entry, b)),
        )
    }

    fn give_up_all_in(&mut self, it: &Reading) -> bool {
        let all = self.waiting_in(it);
        all.iter().for_each(|&b| self.will_not_come(b));
        !all.is_empty()
    }

    fn will_not_come(&mut self, b: BlankId) {
        let for_another_reason = !self.hangs_on_no_term(On::Blank(b));
        self.drop_filling(b);
        self.tasks.in_vain.insert(b, for_another_reason);
    }

    fn give_up_what_waits_in_vain(&mut self, it: &Reading) -> Res {
        let mut more = true;
        while take(&mut more) && !self.nothing_waits() {
            for b in self.waiting_in(it) {
                let (&Origin { cx, text, .. }, built) = (self.origin(b), self.behind(b).is_some());
                // (until a call has gone without a term, what waits unread has no excuse)
                let unread = (!built && !self.tasks.in_vain.is_empty()).then_some(cx);
                let mut on = self.waits_for(b).into_iter().flatten();
                let in_vain = on.any(|on| self.waits_in_vain(on, text, unread));
                if let Some(text) = text.filter(|_| in_vain && !self.waits_by_choice(b)) {
                    let compared = built && !self.hangs_on_no_term(On::Blank(b));
                    self.will_not_come(b);
                    self.leave_undone(cx, text, compared)?;
                    more = true;
                }
            }
        }
        Ok(())
    }

    /// A recursive call that waits for a blank of the entry will not be served.
    fn take_its_calls_as_written(&mut self, it: &Reading) -> Res {
        for b in Vec::from_iter(self.calls_that_wait().filter(|b| b.0 >= it.from.blanks)) {
            let mut on = self.waits_for(b).into_iter().flatten();
            let own = !on.any(|on| self.is_older(it.from, on));
            if own && self.is_open(b) && self.made_in(it.entry, b) {
                self.take_as_written(b);
                self.settle()?;
            }
        }
        Ok(())
    }

    /// Each reading over its own blanks and levels, which go; `since`: so do the levels that were made from then on.
    /// One that is no function of them stays as it is, and what it waits for stays open.
    pub(super) fn over_their_own(&mut self, met: &Met, since: Mark) -> Res<Typed> {
        let (mut read, mut stay) = (Vec::new(), Vec::new());
        for it in met.args.iter().flat_map(Arg::readings) {
            if self.is_only_passed_over(it.text) {
                continue;
            }
            // (levels between which an equation waits are not free)
            let waiting = self.still_waiting(it.from).into_iter();
            let tied = waiting.filter(|it| it.0.is_err()).flat_map(|it| it.3);
            stay.extend(tied.filter(|&on| !self.is_older(it.from, on)));
            match self.over_its_own(met, it)? {
                Ok(both) => read.push((it.text, both)),
                Err(waits) => {
                    stay.push(waits);
                    read.push((it.text, [it.tm, self.quote(met.cx, it.ty)]));
                }
            }
        }
        self.own_are_gone(met, since, (stay, true))?;
        Ok(read)
    }
}
