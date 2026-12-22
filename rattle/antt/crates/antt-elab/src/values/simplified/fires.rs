// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether something fires at the head of a call, and what is shown then. A link is a definition with its arguments, which make the call, and with what waits for
//! the call's value: fields, dimensions and matches. Something fires if a clause is chosen or an elimination goes through; a call that waits for an argument stays.

use super::super::calls::{
    Head, Link, WrittenCalls, arguments, hands_its_eliminator_on, is_app, is_elim,
};
use super::super::read::{Frame, Reader, Whnf};
use super::texts::{
    Heads, field_calls_a_definition, head, headed_by_an_elimination, is_written_as_a_record,
};
use antt_terms::syntax::{Tm, TmId};
use antt_text::readback::ByCases;
use antt_values::{Val, View};

/// How many records deep a call's arguments are searched for what the call is stuck on.
const TUPLES_DEEP: u32 = 2;

/// What a definition does with its arguments.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Sort {
    /// an operation that the machine computes
    Native,
    ByCases,
    /// its body begins with an elimination that chooses no clause
    Eliminates,
    /// none of these, or it does not unfold here
    StandsFor,
}

/// Why a call gives way.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Fired {
    /// a function by cases has chosen one, or a native operation has computed
    AClause,
    /// an elimination that chooses no clause has gone through
    Another,
    /// the call still waits, and is only shown in another form
    Nothing,
}

/// How the next form came of a call.
#[derive(Clone, Copy, PartialEq, Eq)]
enum By {
    Unfolding,
    /// what waited for the call has taken its value apart
    Taking,
    /// the same, and the call came to its value through other calls
    TakingLater,
}

/// How many eliminations wait for the call.
pub(super) fn waiting(link: &Link) -> usize {
    link.rest().iter().filter(|it| !is_app(it)).count()
}

impl Reader<'_, '_> {
    pub(super) fn sort_of_call(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Sort {
        if self.m.is_operation(link.spine.head) {
            return Sort::Native;
        }
        // (a definition that does not unfold here is not judged by its body)
        let body = (link.spine.head.waits()).then(|| self.body_through_a_seal(link.def));
        let Some(body) = body.flatten() else {
            return Sort::StandsFor;
        };
        match headed_by_an_elimination(self.ts, body) {
            Some(Heads::AnEliminator) => Sort::ByCases,
            _ if calls.by_cases(link.def).is_some() => Sort::ByCases,
            Some(Heads::Another) => Sort::Eliminates,
            None if self.goes_through_a_memo(link, calls) => Sort::ByCases,
            None => Sort::StandsFor,
        }
    }

    /// Recursion on deeper parts than the next is compiled through `rec_below`; true of a call of such a function.
    fn goes_through_a_memo(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> bool {
        let hands_on = |body| {
            hands_its_eliminator_on(self.ts, body)
                && matches!(head(self.ts, body), Tm::Def(d, _) if calls.seen.is_a_memo(d))
        };
        calls.by_cases(link.def) == Some(ByCases::ThroughAMemo)
            || self.body_through_a_seal(link.def).is_some_and(hands_on)
            || self.runs_a_functions_step(link, calls)
    }

    /// Whether it is a data type's `rec_below` or `below` applied to the step of a function by cases: the form in which such a call of a `where` function is met.
    fn runs_a_functions_step(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> bool {
        calls.seen.is_a_memo(link.def)
            && arguments(link.frames()).any(|x| {
                let w = self.force(x);
                match (self.link(w), self.marked(w.v)) {
                    (Some(step), _) => calls.seen.is_a_step(step.def),
                    (_, Some(((under, _), _))) => calls.seen.is_a_memo_of(link.def, under),
                    _ => false,
                }
            })
    }

    /// Whether it is a name that an `open` line brought from a record literal, whose field calls a definition. The name counts as that definition.
    pub(super) fn is_an_opened_function(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> bool {
        let Some(&Frame::Proj(label)) = link.rest().first() else {
            return false;
        };
        let label = self.name(label);
        self.is_generated(link.def)
            && (self.maker(link, calls))
                .is_some_and(|body| field_calls_a_definition(self.ts, body, label))
    }

    /// The head form of `v`, reached call by call so that what it holds stays folded. It is kept in `v`'s cell for later readings, unless a blank is solved: then it
    /// may have been read through a solution.
    pub(super) fn end_of(&mut self, v: Val) -> Whnf {
        self.m.meter.probe();
        let first = self.through_solutions(v);
        let mut w = first;
        while w.glued {
            if w.v.waits() && self.m.cell(w.v).some().is_some_and(|it| !it.waits()) {
                return self.force_full(w.v);
            }
            self.step();
            // (a call beneath what waits is taken to its end by itself, so that a nest of calls is gone through once)
            let waited_for = |it: &Link| waiting(it) > 0 && it.spine.head.waits();
            if let Some(link) = self.link(w).filter(waited_for) {
                let call = self.alone(&link);
                let form = self.end_of(call.v);
                w = self.under(form.v, link.rest());
                continue;
            }
            let next = self.unfolding(w);
            w = match next.glued || next.v == w.v {
                true => next,
                false => self.through_solutions(next.v),
            };
        }
        if first.v.waits() && !self.metas.any_is_solved() {
            self.m.set_cell(first.v, w.v);
        }
        w
    }

    /// The call without what stands after its arguments.
    fn alone(&mut self, link: &Link) -> Whnf {
        match link.rest() {
            [] => link.whnf(),
            _ => {
                let call = self.upto(&link.spine, link.spine.arguments());
                self.force(call)
            }
        }
    }

    /// What `on` comes to under the frames.
    fn under(&mut self, on: Val, frames: &[Frame]) -> Whnf {
        let whole = frames.iter().fold(on, |on, frame| match *frame {
            Frame::App(x) => self.m.app(on, x),
            Frame::Proj(label) => self.m.proj(on, label),
            Frame::ExtApp(it) | Frame::Elim(it) => self.m.replay(it, on),
        });
        self.through_solutions(whole)
    }

    /// What the frames after the call's arguments make of the call's value, if that is not stuck.
    pub(super) fn past_the_call(&mut self, link: &Link) -> Option<Whnf> {
        let call = self.alone(link);
        let form = self.end_of(call.v);
        let past = (!form.v.stuck()).then(|| self.under(form.v, link.rest()))?;
        // (a match may give back the very call that it has just taken apart: then that call's value is given)
        let again = self.m.principal_of(past.v);
        if !(past.glued && again.waits() && self.m.was_asked(again)) {
            return Some(past);
        }
        let (mut last, mut next) = (call, self.unfolding(call));
        while self.m.parts(again).len() == 1 && next.glued {
            self.step();
            (last, next) = (next, self.unfolding(next));
        }
        let given = !next.glued && again == last.v;
        Some(if given { self.unfolding(past) } else { past })
    }

    /// `Some` if `past` ends in the fields that were taken of the call, now taken of something else. It tells whether [`Self::maker`] is written as a record.
    pub(super) fn hands_a_field_on(
        &mut self,
        link: &Link,
        past: Whnf,
        calls: &WrittenCalls<'_>,
    ) -> Option<bool> {
        let frames = (past.v.neutral()).then(|| self.spine(past.v).frames)?;
        let mut now = frames.iter().rev().filter(|it| !is_app(it));
        let mut then = link.rest().iter().rev().filter(|it| !is_app(it));
        let alike = then
            .all(|a| matches!((a, now.next()), (Frame::Proj(a), Some(Frame::Proj(b))) if a == b));
        alike.then(|| {
            (self.maker(link, calls)).is_some_and(|it| is_written_as_a_record(self.ts, it))
        })
    }

    /// The body of the last definition among [`Self::names_on_the_way`] that was unfolded.
    fn maker(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Option<TmId> {
        let call = self.alone(link);
        let call = self.link(call)?;
        let way = self.names_on_the_way(&call, calls);
        let last = self.link(*way.iter().rev().nth(1)?)?;
        self.body_through_a_seal(last.def)
    }

    /// The link, then what it unfolds to, one form after the other, as long as each is a bare call that only stands for something.
    pub(super) fn names_on_the_way(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Vec<Whnf> {
        let mut all = vec![link.whnf()];
        while let Some(last) = self.link(all[all.len() - 1])
            && last.rest().is_empty()
            && self.sort_of_call(&last, calls) == Sort::StandsFor
        {
            self.step();
            all.push(self.unfolding(last.whnf()));
        }
        all
    }

    /// What is shown in place of the link, and why: something fires at its head, antt numbered its name, or a match waits for its call, so that no name stands for
    /// the whole. `None`: it stays. `taken`: how many eliminations waited for the call at which the reading began.
    pub(super) fn gives_way(
        &mut self,
        (link, taken): (&Link, usize),
        calls: &WrittenCalls<'_>,
    ) -> Option<(Whnf, Fired)> {
        self.step();
        // (a memo at a function's step is unfolded to the function's eliminator, from which the call is recognized)
        let a_memo = self.runs_a_functions_step(link, calls)
            && (self.body_through_a_seal(link.def))
                .is_some_and(|it| headed_by_an_elimination(self.ts, it).is_some());
        let (a_match, taken) = (link.rest().iter().any(is_elim), taken.max(waiting(link)));
        if a_memo || self.is_numbered(link.def) {
            let next = Some(self.unfolding(link.whnf())).filter(|it| it.v != link.v)?;
            let fired = match self.sort_of_call(link, calls) {
                Sort::ByCases => Fired::AClause,
                _ => Fired::Nothing,
            };
            let found = match a_memo || a_match {
                true => Err(next),
                false => self.comes_to((link, taken), (next, By::Unfolding), fired, calls),
            };
            return Some(found.unwrap_or_else(|it| (it, Fired::Nothing)));
        }
        if link.rest().is_empty() {
            return self.call_gives_way((link, taken), calls);
        }
        // Something waits for the call: `its` is what the call gives way to by itself, `past` what the waiting frames make of its value.
        let call = self.alone(link);
        let more = taken - waiting(link);
        let its = (self.link(call)).and_then(|call| self.call_gives_way((&call, more), calls));
        let past = (its.filter(|it| it.0.glued && !a_match).is_none())
            .then(|| self.past_the_call(link))
            .flatten();
        let fired = its.map_or(Fired::Another, |it| it.1);
        let by = match (its, self.link(call)) {
            (Some((value, _)), Some(call)) => {
                let way = self.names_on_the_way(&call, calls);
                let at_once = self.unfolding(way[way.len() - 1]) == value;
                if at_once { By::Taking } else { By::TakingLater }
            }
            _ => By::Taking,
        };
        match past {
            Some(past) if a_match => {
                let found = self.comes_to((link, taken), (past, by), fired, calls);
                Some(found.unwrap_or_else(|it| (it, fired)))
            }
            Some(past)
                if its.is_none() && self.hands_a_field_on(link, past, calls) == Some(false) =>
            {
                None
            }
            Some(past) => self.comes_to((link, taken), (past, by), fired, calls).ok(),
            None if a_match => Some((self.end_of(link.v), Fired::Nothing)),
            None => its.map(|it| (self.under(it.0.v, link.rest()), fired)),
        }
    }

    /// [`Self::gives_way`] for a call with nothing after its arguments. One that only stands for another keeps its name unless something fires there.
    fn call_gives_way(
        &mut self,
        (call, taken): (&Link, usize),
        calls: &WrittenCalls<'_>,
    ) -> Option<(Whnf, Fired)> {
        self.m.meter.probe();
        let way = self.names_on_the_way(call, calls);
        let last = self.link(way[way.len() - 1])?;
        if way.len() > 1 {
            let found = match last.rest() {
                [] => self.call_gives_way((&last, taken), calls),
                _ => {
                    let before = self.link(way[way.len() - 2])?;
                    let next = (last.whnf(), By::Unfolding);
                    (self.comes_to((&before, taken), next, Fired::Another, calls)).ok()
                }
            };
            return found.filter(|it| it.1 != Fired::Nothing);
        }
        match self.sort_of_call(call, calls) {
            Sort::Native => {
                let a_literal = |x| {
                    let x = self.end_of(x).v;
                    self.datum(x).is_some_and(|it| self.m.is_native(it))
                };
                let end = (arguments(call.frames()).all(a_literal)).then(|| self.end_of(call.v))?;
                (!end.v.stuck() && !self.is_a_function(end.v)).then_some((end, Fired::AClause))
            }
            Sort::StandsFor => None,
            sort => {
                let (first, by_cases) = (self.unfolding(call.whnf()), sort == Sort::ByCases);
                let fired = if by_cases {
                    Fired::AClause
                } else {
                    Fired::Another
                };
                self.comes_to((call, taken), (first, By::Unfolding), fired, calls)
                    .ok()
            }
        }
    }

    /// Whether `call` has fired, where `first` is the form that follows it. It has if what follows comes to a call for which no match and no more than `taken`
    /// eliminations wait, to a value that is no function, or to something stuck on none of its arguments. `Ok`: what is shown. `Err`: it has not fired; what is
    /// shown if it has no name to keep.
    fn comes_to(
        &mut self,
        (call, taken): (&Link, usize),
        (first, by): (Whnf, By),
        fired: Fired,
        calls: &WrittenCalls<'_>,
    ) -> Result<(Whnf, Fired), Whnf> {
        // `at_once`: no call has come between but those that antt made to carry the match
        let (mut next, mut at_once) = (first, by != By::TakingLater);
        let mut through_a_memo = by == By::Unfolding && self.goes_through_a_memo(call, calls);
        // `case`: the last match on the way that antt made a definition of; `beneath`: a stuck call for which more waits
        let (mut case, mut beneath) = (None, None);
        while let Some(link) = self.link(next) {
            self.step();
            let hands_on = link.rest().is_empty()
                && calls.seen.is_a_memo(link.def)
                && (through_a_memo || self.runs_a_functions_step(&link, calls));
            through_a_memo |= hands_on;
            if (hands_on || self.is_numbered(link.def)) && link.spine.head.waits() {
                next = self.unfolding(next);
                if !(through_a_memo || calls.seen.is_a_step(link.def))
                    && self.sort_of_call(&link, calls) == Sort::ByCases
                    && arguments(call.frames()).all(|x| self.force(x).v != link.v)
                {
                    case = Some(link);
                }
            } else if waiting(&link) <= taken && !link.rest().iter().any(is_elim) {
                return Ok((next, fired));
            } else if let Some(past) = self.past_the_call(&link) {
                if at_once && self.is_an_opened_function(&link, calls) {
                    let function = self.link(past).filter(|it| it.rest().is_empty());
                    return (function.and_then(|it| self.call_gives_way((&it, taken), calls)))
                        .ok_or(past);
                }
                (next, at_once) = (past, false);
            } else {
                (next, at_once) = (self.end_of(next.v), false);
                beneath = Some(link);
            }
        }
        let Some(stuck) = self.stuck(next) else {
            return (!self.is_a_function(next.v))
                .then_some((next, fired))
                .ok_or(next);
        };
        let a_match_waits = stuck.1.frames.iter().any(is_elim);
        let direct = at_once && next == first;
        let chosen = direct || at_once && through_a_memo;
        let nameless = self.is_numbered(call.def) || call.rest().iter().any(is_elim);
        let (all, itself) = (stuck.1.frames.len(), std::slice::from_ref(call));
        // (fields that were taken of the call, and are taken again, wait for nothing new)
        let mut own = stuck.1.frames.as_slice();
        if by == By::TakingLater && self.hands_a_field_on(call, next, calls).is_some() {
            for _ in 0..waiting(call) {
                own = &own[..own.iter().rposition(|it| !is_app(it)).unwrap_or(0)];
            }
        }
        let for_an_argument = |r: &mut Self| {
            let mut both = [Some(call), case.as_ref()].into_iter().flatten();
            both.any(|it| r.waits_for_an_argument(it, (stuck.0, own), calls))
        };
        let waits = match stuck.0 {
            // (no more waits for the stuck call than was taken of the first)
            _ if beneath.as_ref().is_some_and(|it| waiting(it) <= taken) => true,
            _ if by == By::Taking && direct => false,
            Head::Var(_) if by == By::Taking && !a_match_waits => false,
            _ if by == By::Taking && self.hands_a_field_on(call, first, calls) == Some(true) => {
                false
            }
            Head::Unstable(_) if all == 0 => direct,
            _ if chosen && fired == Fired::AClause && !a_match_waits => false,
            // (its patterns are nested, so it may wait for a part of an argument; the memo tells which call is stuck)
            _ if through_a_memo && a_match_waits => {
                !self.another_call_is_stuck((&stuck, all), itself, calls)
                    && (at_once || for_an_argument(self))
            }
            _ => for_an_argument(self),
        };
        // (a form with a private field does not paste back)
        let waits = waits || !a_match_waits && self.takes_a_hidden_field(&stuck.1, calls);
        let named = (beneath.filter(|_| !waits || nameless))
            .and_then(|it| self.stuck_call_beneath(it, all, calls));
        match waits {
            true => Err(named.unwrap_or(next)),
            false => Ok((named.unwrap_or(next), fired)),
        }
    }

    /// Among `first` and its unfoldings, which come to a stuck value of so many `frames`: the last call by cases that is stuck by itself and that the place can write,
    /// with what is taken of it.
    fn stuck_call_beneath(
        &mut self,
        first: Link,
        frames: usize,
        calls: &WrittenCalls<'_>,
    ) -> Option<Whnf> {
        let (mut next, mut found) = (Some(first), None);
        while let Some(link) = next.filter(|it| !it.rest().iter().any(is_elim)) {
            self.step();
            if self.sort_of_call(&link, calls) == Sort::ByCases
                && !calls.seen.is_a_memo(link.def)
                && calls.seen.can_be_written_here(link.def)
                && self.the_call_alone_waits(&link, frames)
            {
                found = Some(link.whnf());
            }
            let after = self.unfolding(link.whnf());
            next = self.link(after);
        }
        found
    }

    /// Whether the stuck value to which the call has come takes apart one of its arguments, or a component of one that is a tuple.
    fn waits_for_an_argument(
        &mut self,
        call: &Link,
        (head, end): (Head, &[Frame]),
        calls: &WrittenCalls<'_>,
    ) -> bool {
        let matches = |frames: &[Frame]| frames.iter().filter(|it| is_elim(it)).count();
        let waiting = matches(end);
        let mut todo = Vec::from_iter(arguments(call.frames()).map(|x| (x, 0)));
        // (`J` and `J'` wait for their sixth argument alone, the proof of the equation)
        if (calls.seen.prim()).is_some_and(|it| [it.j, it.j_sym].contains(&call.def)) {
            todo = todo.into_iter().skip(5).take(1).collect();
        }
        // (what needs no computing comes first)
        todo.sort_by_key(|it| !it.0.waits());
        while let Some((x, deep)) = todo.pop() {
            let asked = x.waits() && self.m.was_asked(x);
            let mut w = self.force(x);
            // (where no match waits, what is taken apart was computed already or needs no computing: an argument that does is left alone)
            if waiting == 0
                && !asked
                && let Some(link) = self.link(w)
                && link.spine.head.waits()
                && !self.m.was_asked(link.spine.head)
            {
                let way = self.names_on_the_way(&link, calls);
                w = way[way.len() - 1];
                if w.v.waits() {
                    continue;
                }
            }
            let w = self.end_of(w.v);
            if let View::Rec(_, fields) = self.m.view(w.v)
                && deep < TUPLES_DEEP
            {
                todo.extend(fields.iter().map(|it| (it, deep + 1)));
            }
            let Some((_, its)) = self.stuck(w).filter(|it| it.0 == head) else {
                continue;
            };
            let beyond = end.get(its.frames.len()..).unwrap_or_default();
            if matches(&its.frames) < waiting
                || !beyond.iter().all(is_app)
                    && (its.frames.iter().zip(end)).all(|(a, b)| self.same_frame(a, b))
            {
                return true;
            }
        }
        false
    }
}
