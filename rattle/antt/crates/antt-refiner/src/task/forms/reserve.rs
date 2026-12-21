// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A term that is tried while another is held ready (s4 R4.13.9).

use crate::text::Rule;
use crate::wait::{Because, Ending, Ends, Mark, Role};
use crate::{Cx, El, Goal, Out, Res};
use antt_tree::Finding;
use antt_tree::finding::Matter;
use antt_tree::syntax::{CallId, Tm as Text, TmId};
use antt_values::{BlankId, Val};

impl El<'_, '_> {
    /// At a goal that is known, or beside a hole.
    pub(in crate::task) fn or_else(
        &mut self,
        cx: Cx,
        e: TmId,
        call: CallId,
        goal: Goal,
    ) -> Res<Out> {
        let &[first, reserve] = &self.tree[self.tree[call].args] else {
            let what = "a tactic with a term in reserve takes two terms";
            return Err(Finding::internal(self.tree.at(e), what));
        };
        let (inside, served) = (self.inside_a_call(cx), self.tasks.served.len());
        let goal = Goal {
            want: false,
            ..goal
        };
        let out = match self.is_a_call_with_lists_alone(first) {
            true => self.first_of(inside, first, goal, Some(reserve)),
            false => self.try_with_a_reserve(inside, [first, reserve], goal),
        }?;
        let tm = self.named_if_large(cx, e, goal.ty, out.tm, [served..usize::MAX, 0..0])?;
        Ok(if tm == out.tm { out } else { Out::term(tm) })
    }

    fn try_with_a_reserve(&mut self, cx: Cx, [first, reserve]: [TmId; 2], goal: Goal) -> Res<Out> {
        self.tasks.kept.push(false);
        let number = self.tasks.kept.len();
        let tried = self.with_standing(cx, |it| {
            (it.tried, it.reserve, it.in_a_try, it.lists) = (true, true, number as u32, 0)
        });
        let (since, forms, trial) = (self.mark(), self.forms_lifted(), self.begin_trial());
        let mut found = self.check(tried, first, goal);
        let in_vain =
            |el: &Self, it: &Res<Out>| it.as_ref().is_err_and(|no| el.has_looked_in_vain(no));
        // (a fault in what was read is told)
        if found.is_ok() || in_vain(self, &found) {
            found = (self.horizon(since, Ends::AnEntry(Ending::Tried))).and(found);
        }
        if in_vain(self, &found) {
            found = self.levels_hold(since).and(found);
        }
        let stays = self.has_a_hole(first) || self.has_lifted_a_form(forms, first);
        if in_vain(self, &found) && !stays && self.nothing_waits_since(since) {
            self.drop_trial(trial).does_not_count(Because::ItsNoAlone);
            self.pass_over(first, Rule::Reserve);
            return self.check(cx, reserve, goal);
        }
        self.tasks.kept[number - 1] = true;
        let out = self.keep_with(trial, found).inspect_err(|no| {
            if let Matter::ByATactic { answer, .. } = no.matter {
                self.make_final(answer);
            }
        })?;
        self.leave_in_reserve(cx, reserve, goal.ty, since)?;
        Ok(out)
    }

    /// The refusal may have the term around undone, so what is written before it has to be read now.
    pub fn may_be_given_up(&self, cx: Cx, no: &Finding) -> bool {
        self.standing(cx).reserve && self.no_of(no).is_some()
    }

    /// The text is not needed, since what was read from the mark on serves. A hole in it is shown, unless it can hide nothing.
    pub(in crate::task) fn leave_in_reserve(
        &mut self,
        cx: Cx,
        text: TmId,
        ty: Val,
        since: Mark,
    ) -> Res {
        if self.has_a_hole(text) && !self.spares_a_hole(cx, text, since) {
            let cx = self.with_standing(cx, |it| it.aside = true);
            let both = [self.check_part(cx, text, ty)?, self.quote(cx, ty)];
            self.owe_term(cx, both, self.tree.at(text), true);
            return Ok(());
        }
        self.pass_over(text, Rule::Reserve);
        Ok(())
    }

    /// In a plain body, where all that serves has its term.
    fn spares_a_hole(&self, cx: Cx, text: TmId, since: Mark) -> bool {
        let mut blanks = (since.blanks..self.mark().blanks).map(BlankId);
        !(self.stands(cx).in_a_type || self.in_an_entry(cx) || self.standing(cx).aside)
            && !blanks.any(|b| self.is_open(b) && self.role(b) == Role::StandIn)
            && !self.is_in_a_recursive_call(text)
    }

    fn is_in_a_recursive_call(&self, text: TmId) -> bool {
        let tree = self.tree;
        let recurs = |mut t: TmId| {
            while let Text::App(head, _) | Text::Section(head, _) = tree[t] {
                t = head;
            }
            matches!(tree[t], Text::Sibling(_))
        };
        let all = (0..tree.tms()).map(TmId::new);
        let mut calls = all.filter(|&t| self.names_a_member(t) && recurs(t));
        calls.any(|t| self.holds_text(t, text))
    }

    /// Of a group none of whose holes was met: a hole in reserve is not spared beside a call in lists that gave no term.
    pub(in crate::task) fn no_hole_is_spared_past_a_no(&self) -> Res {
        let tree = self.tree;
        let left = Vec::from_iter(self.read.in_reserve().filter(|&t| self.has_a_hole(t)));
        let holds = |t: TmId| match tree[t] {
            Text::Call(call) => tree[tree[call].args].iter().any(|it| left.contains(it)),
            _ => false,
        };
        for call in (0..tree.tms()).map(TmId::new).filter(|&t| holds(t)) {
            let mut passed = self.tasks.passed.iter();
            if let Some(it) = passed.find(|it| self.holds_text(call, it.met.e)) {
                return Err(self.as_it_was_said(it));
            }
            let mut unmade = self.tasks.unmade.iter();
            if let Some(it) = unmade.find(|it| self.holds_text(call, it.e)) {
                return Err(self.has_no_goal(it.e, it.call, it.tactic(self)));
            }
        }
        Ok(())
    }
}
