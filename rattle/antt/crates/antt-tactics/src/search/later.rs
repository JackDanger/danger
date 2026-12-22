// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a call tries before it refuses: means that could lose or change a proof if they came first.

use super::Means;
use super::course::{AtHand, Call, Ended, Found};
use super::words::Tried;
use crate::matcher::HeldBack;
use crate::no::Res;
use crate::tc::{Tc, not_too_deep, within};
use antt_tree::call::Follows;
use antt_values::{Binder, Node, Tm, Val};
use std::rc::Rc;

/// The share of each later search.
const A_SEARCH: u64 = 500_000;
/// The steps of a last try, and those at which a later search that runs past its share is broken off.
const A_LAST_TRY: u64 = 1_000_000;
/// The steps in which the goal is written out.
const TO_WRITE_OUT: u64 = 100_000;

type Came = Res<Option<Found>>;

/// The bound of a later search is told only if there was none.
fn tells(tried: &mut Tried, ended: Ended, may: Means) {
    if tried.met().is_none() {
        tried.notes(ended, may.unknowns);
    }
}

impl Call<'_, '_, '_> {
    /// `Tc::a_later_step`, with the call in hand.
    fn a_later_step(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> Came) -> Came {
        let tc = &*self.tc;
        let (steps, doing, notes) = (tc.for_a_step(steps), tc.doing.clone(), tc.notes.len());
        let done = not_too_deep(self, |it| it.tc, |it| within(it, |it| it.tc, steps, work));
        self.tc.doing = doing;
        if done.is_none() {
            self.tc.notes.truncate(notes);
            self.tc.matcher.cut_short.set(true);
        }
        done.flatten().unwrap_or(Ok(None))
    }

    /// One search, on the share of a later one.
    fn once_more(&mut self, goal: Val, may: Means, tried: &mut Tried) -> Came {
        self.gives(Some(self.share(A_SEARCH)));
        let came = self.searches(goal, self.depth, may)?;
        Ok(came
            .map_err(|it| tells(tried, it, may))
            .ok()
            .map(|it| (it, "")))
    }

    /// One of the searches at the end of an attempt: whether it reads under binders, and numerals as successors.
    fn a_later_search(
        &mut self,
        [second, peels]: [bool; 2],
        tried: &mut Tried,
        work: impl FnOnce(&mut Self, &mut Tried) -> Came,
    ) -> Came {
        let (was, mut ended) = ((self.rules.rounds.second, self.rules.rewrites), false);
        self.puts(AtHand::Listed);
        (self.rules.rounds.second, self.rules.rewrites) = (second, false);
        self.rules.search.peels = peels;
        let came = self.a_later_step(self.share(A_LAST_TRY), |call| {
            let came = work(call, tried);
            ended = true;
            came
        });
        tried.cut_short |= !ended;
        (self.rules.rounds.second, self.rules.rewrites) = was;
        self.rules.search.peels = false;
        self.puts(AtHand::Facts);
        came
    }

    /// None has what later means put at hand, or fits a rule twice.
    fn later_searches(&mut self, goal: Val, tried: &mut Tried) -> Came {
        let mut may = Means {
            fits_once: true,
            ..Means::default()
        };
        let once = |may| move |call: &mut Self, tried: &mut Tried| call.once_more(goal, may, tried);
        if tried.second_fit_ran_out
            && let found @ Some(_) = self.a_later_search([true, false], tried, once(may))?
        {
            return Ok(found);
        }
        may.records = true;
        if self.rules.search.met_a_numeral.get()
            && let found @ Some(_) = self.a_later_search([true, true], tried, once(may))?
        {
            return Ok(found);
        }
        if !self.rules.search.met.refl {
            return Ok(None);
        }
        (may.unknowns, may.refl_settles) = (true, true);
        self.a_later_search([false; 2], tried, |call, tried| {
            if let found @ Some(_) = call.once_more(goal, may, tried)? {
                return Ok(found);
            }
            may.records = false;
            let unknowns = false;
            let tries = [Means { unknowns, ..may }, may];
            let came = call.looks_for_an_empty_type(goal, call.share(A_SEARCH), &tries)?;
            if let Err(Some((ended, unknowns))) = came {
                tells(tried, ended, Means { unknowns, ..may });
            }
            Ok(came.ok())
        })
    }

    /// `work` on rules of its own, which stay if it gives a proof. `Err`: whether a fit at what a clause has left was wanted.
    fn anew(
        &mut self,
        steps: u64,
        [late, fired]: [bool; 2],
        work: impl FnOnce(&mut Self) -> Came,
    ) -> Res<Result<Found, bool>> {
        let mut rules = self.fresh_rules();
        rules.late = Some(Rc::new(HeldBack::new(late)));
        rules.at_what_fired = Rc::new(HeldBack::new(fired));
        rules.search.keeps_the_listed = !late;
        let first = std::mem::replace(&mut self.rules, rules);
        let kept = std::mem::take(&mut self.kept);
        let (notes, fails) = (self.tc.notes.len(), self.asked.goal_fails);
        (self.asked.spent, self.asked.more.on) = ([0; 2], late);
        self.tc.counts_anew();
        let came = self.a_later_step(steps, work);
        self.asked.goal_fails = fails;
        if let Some(found) = came? {
            return Ok(Ok(found));
        }
        self.tc.notes.truncate(notes);
        self.kept = kept;
        let its = std::mem::replace(&mut self.rules, first);
        Ok(Err(its.at_what_fired.wanted.get()))
    }

    fn whole_again(&mut self, goal: Val) -> Came {
        match self.attempt(goal)? {
            Ok(found) => Ok(Some(found)),
            Err(mut tried) => self.later_searches(goal, &mut tried),
        }
    }

    /// After the first attempt. With a proof, `self.rules` are those of the attempt that found it.
    pub fn before_refusing(&mut self, goal: Val, tried: &mut Tried) -> Came {
        if let found @ Some(_) = self.later_searches(goal, tried)? {
            return Ok(found);
        }
        if self.asked.goal_fails {
            return Ok(None);
        }
        let (more, last) = (self.asked.more.wanted.get(), self.asked.last.wanted.get());
        let late = more || (self.rules.late.as_ref()).is_some_and(|it| it.wanted.get());
        // (no later attempt, if every refusal of `grind` was final)
        if more || !self.asked.refused {
            let mut fired = self.rules.at_what_fired.wanted.get();
            if late || tried.counted_twice {
                match self.anew(u64::MAX, [true, false], |it| it.whole_again(goal))? {
                    Ok(found) => return Ok(Some(found)),
                    Err(wanted) => fired |= wanted,
                }
            }
            if fired && let Ok(it) = self.anew(u64::MAX, [late, true], |it| it.whole_again(goal))? {
                return Ok(Some(it));
            }
            if self.tc.matcher.last_try.wanted.get() {
                self.tc.matcher.last_try.on = true;
                let came = self.anew(u64::MAX, [true, false], |it| it.whole_again(goal));
                self.tc.matcher.last_try.on = false;
                if let Ok(found) = came? {
                    return Ok(Some(found));
                }
            }
        }
        if last && self.tc.has_the_last_word() {
            self.asked.last.on = true;
            let course = |call: &mut Self| call.asks_grind(goal, &mut Vec::new());
            let came = self.anew(u64::MAX, [false; 2], course);
            self.asked.last.on = false;
            if let Ok(found) = came? {
                return Ok(Some(found));
            }
        }
        self.last_tries(goal, late, tried)
    }

    /// A failed one leaves no mark.
    fn a_last_try(
        &mut self,
        late: bool,
        guesses: bool,
        work: impl FnOnce(&mut Self) -> Came,
    ) -> Came {
        let (met, steps) = (self.tc.met_a_bound, self.share(A_LAST_TRY));
        (self.tc.matcher.instances.on, self.tc.matcher.guesses.on) = (true, guesses);
        let came = self.anew(steps, [late, false], work);
        (self.tc.matcher.instances.on, self.tc.matcher.guesses.on) = (false, false);
        let came = came?.ok();
        if came.is_none() {
            self.tc.met_a_bound = met;
        }
        Ok(came)
    }

    /// One search under binders, with records built, in which a function that a rule applies is taken apart.
    fn guesses(&mut self, goal: Val, late: bool, tried: &mut Tried) -> Came {
        let (mut its, records) = (Tried::default(), true);
        let came = self.a_last_try(late, true, |call| {
            call.rules.rounds.second = true;
            let may = Means {
                records,
                ..Means::default()
            };
            call.once_more(goal, may, &mut its)
        });
        if tried.met().is_none() && its.bound.is_some() {
            (tried.bound, tried.bound_of_a_guess) = (its.bound, true);
        }
        came
    }

    fn last_tries(&mut self, goal: Val, late: bool, tried: &mut Tried) -> Came {
        if self.tc.matcher.instances.wanted.get()
            && self.tc.may_try_again()
            && let found @ Some(_) = self.a_last_try(late, false, |it| it.whole_again(goal))?
        {
            return Ok(found);
        }
        if self.tc.matcher.guesses.wanted.get() && self.tc.may_try_again() {
            tried.beside = holds_a_guess_back(self.tc, goal);
            if !tried.beside
                && let found @ Some(_) = self.guesses(goal, late, tried)?
            {
                return Ok(found);
            }
        }
        let tc = &mut *self.tc;
        let besides = !(Follows::THE_HOST | Follows::A_WORD | Follows::MORE_STEPS);
        let written = (tc.matcher.met_a_call
            && tc.tries_again()
            && !tc.stands.follows.any(besides)
            && !tc.puts_off_a_try()
            && !(tc.is_brief() && tc.may_be_passed_over()))
        .then(|| {
            tc.a_look(TO_WRITE_OUT, |tc| {
                written_out(tc, goal).filter(|_| !holds_a_guess_back(tc, goal))
            })
        });
        match written.flatten().flatten() {
            Some(goal) if self.tc.may_try_again() => {
                tried.written_out = Some(goal);
                self.guesses(goal, late, tried)
            }
            _ => Ok(None),
        }
    }
}

/// Whether other text may compute with what a guess would choose.
fn holds_a_guess_back(tc: &mut Tc, goal: Val) -> bool {
    let (cx, it) = (tc.cx, &tc.stands);
    let read = tc.read_by_others() || it.unfoldable || it.in_a_type;
    if !(read || it.named) {
        return antt_refiner::holds_data(tc.m, cx, goal);
    }
    (read || antt_refiner::may_hold_data(tc.m, cx, goal))
        && !antt_refiner::is_a_statement_at_sight(tc.m, cx, goal)
}

/// How many terms the type of a definition takes first, as it is written.
fn arguments(tc: &mut Tc, d: antt_values::DefId) -> u32 {
    let (mut ty, mut n) = (tc.m.declared_type(d), 0);
    if let Node::Sub(it, ..) = tc.m.node(ty) {
        ty = it;
    }
    while let Node::Pi(dom, rest) = tc.m.node(ty)
        && !matches!(
            tc.m.node(dom),
            Node::Interval | Node::CofSort | Node::PrfSort(_)
        )
    {
        (ty, n) = (rest, n + 1);
    }
    n
}

/// The goal with `λ x̄. f x̄` for each definition `f` that it names short of its arguments, if it names one.
fn written_out(tc: &mut Tc, goal: Val) -> Option<Val> {
    let cx = tc.cx;
    let (goal, x) = (tc.reading(cx, goal)?, tc.m.name("x"));
    let new = longer(tc, goal, x, &mut Default::default());
    (new != goal).then(|| tc.m.eval_in(cx.env, new))
}

fn longer(tc: &mut Tc, t: Tm, x: antt_values::Name, done: &mut antt_values::Map<Tm, Tm>) -> Tm {
    tc.m.deeper();
    if let Some(&it) = done.get(&t) {
        return it;
    }
    let (head, args) = tc.m.terms.applied(t);
    let new = if let Some((d, _)) = tc.m.terms.def(head) {
        let args = Vec::from_iter(args.iter().map(|&it| longer(tc, it, x, done)));
        let lacks = arguments(tc, d).saturating_sub(args.len() as u32);
        let mut all = Vec::from_iter(args.into_iter().map(|it| tc.m.shift(it, lacks)));
        all.extend((0..lacks).rev().map(|k| tc.m.out().var(k)));
        let call = tc.app(head, &all);
        (0..lacks).fold(call, |body, _| tc.m.out().lam(x, Binder::Term, body))
    } else if let kids @ [_, ..] = tc.m.terms.children(t) {
        let kids = Vec::from_iter(kids.iter().map(|&it| longer(tc, it, x, done)));
        tc.m.out().remake(t, &kids)
    } else {
        t
    };
    done.insert(t, new);
    new
}
