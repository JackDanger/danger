// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls of a row, in turn.

use super::{Before, Lists};
use crate::task::{Came, Heard, Met, Row, Wanted, sight_of};
use crate::text::Rule;
use crate::unify::give_unit;
use crate::wait::{Because, Ending, Mark, On, Role, Speaks, Until, When};
use crate::{Cx, El, Goal, Out, Res};
use antt_tree::call::{Form, No, Reads};
use antt_tree::finding::TacticRefused;
use antt_tree::made::{NoteKind, OfACall, Shows};
use antt_tree::syntax::{CallId, Tm as Text, TmId};
use antt_values::{BlankId, Set, Val};
use std::mem::take;
use std::rc::Rc;

/// A row on its way.
struct Turns {
    cx: Cx,
    e: TmId,
    goal: Goal,
    /// each with whether it is written in a row inside
    calls: Vec<(TmId, CallId, bool)>,
    /// the call in hand, and the first after which all list bare names alone
    next: usize,
    names_after: usize,
    number: u32,
    reserve: Option<TmId>,
    begun: Mark,
    /// since when the call in hand has not waited
    since: Mark,
    refused: Vec<Refused>,
    /// the recursive calls that were served in the lists
    served: Vec<usize>,
    /// if the call in hand holds a form and nothing else was open: what to go back to
    withdraws: Option<(crate::lift::Mark, crate::told::Mark)>,
}

/// Why a call gave no term.
#[derive(Clone)]
struct Refused {
    call: TmId,
    /// that call, or the inner call that said no
    met: Rc<Met>,
    heard: Heard,
}

impl Refused {
    fn is_inner(&self) -> bool {
        self.met.e != self.call
    }
}

enum Turn {
    Done(Out),
    Next(Box<Turns>),
}

impl El<'_, '_> {
    /// `e`: a row, or a call with lists alone that has a term in reserve.
    pub(in crate::task) fn first_of(
        &mut self,
        cx: Cx,
        e: TmId,
        goal: Goal,
        reserve: Option<TmId>,
    ) -> Res<Out> {
        let calls = self.calls_of_a_row(e, reserve.is_some())?;
        let more = |it: &(TmId, CallId, bool)| !self.lists_names_alone(it.1);
        let row = Turns {
            cx,
            e,
            goal,
            next: 0,
            names_after: calls.iter().rposition(more).unwrap_or(0),
            calls,
            number: self.row_begins(),
            reserve,
            begun: self.mark(),
            since: self.mark(),
            refused: Vec::new(),
            served: Vec::new(),
            withdraws: None,
        };
        self.in_turn(row.number, |_| Ok(Turn::Next(Box::new(row))))
    }

    /// `inside`: it is the first term of a call, so the calls of a row count as written in a row inside.
    fn calls_of_a_row(&mut self, e: TmId, inside: bool) -> Res<Vec<(TmId, CallId, bool)>> {
        let (mut calls, mut work) = (Vec::new(), vec![(e, u32::from(inside))]);
        while let Some((t, depth)) = work.pop() {
            let refuse = TacticRefused::NoCallWithListsAlone.at(self.tree.at(t));
            let call = match self.tree[t] {
                Text::Call(call) if self.is_a_call_with_lists_alone(t) => call,
                _ => return Err(refuse),
            };
            self.mark_read(t);
            if self.met(t, call)?.0.form != Form::FirstOf {
                calls.push((t, call, depth > 1));
                continue;
            }
            let from = work.len();
            for &list in &self.tree[self.tree[call].args] {
                self.takes_apart(list);
                work.extend(self.listed(list).into_iter().map(|it| (it.0, depth + 1)));
            }
            if work.len() == from {
                return Err(refuse);
            }
            work[from..].reverse();
        }
        Ok(calls)
    }

    fn lists_names_alone(&self, call: CallId) -> bool {
        let all = self.tree[self.tree[call].args].iter();
        all.flat_map(|&list| self.listed(list))
            .all(|(t, _)| match self.tree[t] {
                Text::Back(t) => self.is_a_bare_name(t),
                _ => self.is_a_bare_name(t),
            })
    }

    /// The numbers go on through the runs, so that no machine of an earlier run is taken.
    fn row_begins(&mut self) -> u32 {
        self.tasks.answers.rows += 1;
        let number = self.tasks.answers.rows;
        self.tasks.rows.push(Row {
            number,
            answers: Some(Vec::new()),
            earlier: 0,
            told: false,
            tasks: Vec::new(),
        });
        number
    }

    /// Its answers serve the next run only all together, since each call has built on those before it. To end it again does nothing.
    fn row_ends(&mut self, number: u32, at_its_end: bool) {
        let rows = &mut self.tasks.rows;
        if let Some(k) = rows.iter().rposition(|it| it.number == number) {
            let row = rows.remove(k);
            if let Some(all) = row.answers.filter(|_| at_its_end) {
                self.tasks.answers.keep(all, row.told);
            }
            self.tactics.row_ends(number);
        }
    }

    /// `first`, and the turns that follow it.
    fn in_turn(&mut self, number: u32, first: impl FnOnce(&mut Self) -> Res<Turn>) -> Res<Out> {
        self.m.meter.probe();
        let mut turn = first(self);
        loop {
            turn = match turn.inspect_err(|_| self.row_ends(number, false))? {
                Turn::Done(out) => return Ok(out),
                Turn::Next(row) => self.when_all_in_reach_is_known(row),
            }
        }
    }

    fn call_in_hand(&mut self, row: &Turns) -> Res<(Met, Vec<(usize, TmId)>)> {
        let (e, call, _) = row.calls[row.next];
        let goal = (!self.met(e, call)?.1.states).then_some(row.goal);
        let (mut met, lists) = self.begin_call(row.cx, e, call, goal)?;
        (met.row, met.stands.tried) = (Some(row.number), true);
        Ok((met, lists))
    }

    /// A no is passed over, so what may prove a side condition is waited for before the lists can decide anything.
    fn when_all_in_reach_is_known(&mut self, row: Box<Turns>) -> Res<Turn> {
        if row.next == row.calls.len() {
            let no = self.to_be_told(&row);
            return self.ends_refused(row, no);
        }
        if self.nothing_open() {
            return self.read_and_make(row);
        }
        // (a blank at a type with one element holds up no row)
        for on in self.open_now() {
            if let On::Blank(b) = on {
                self.unwatched(|el| give_unit(el, b));
            }
        }
        self.settle()?;
        let (cx, ty, number) = (row.cx, row.goal.ty, row.number);
        let met = Rc::new(self.call_in_hand(&row)?.0);
        let (call, goal) = ((met.e, met.call), met.goal);
        if self.holds_up_its_text(cx, met.call, goal).is_some() {
            let go = move |el: &mut El| el.in_turn(number, |el| el.read_and_make(row));
            return (self.once_it_may_be_read(cx, call, goal, ty, go)).map(Turn::Done);
        }
        if self.variables_wait_for(&met).is_none() {
            return self.read_and_make(row);
        }
        let barred = met.tactic(self).by_hypotheses && self.passes_over_nothing(&met);
        let speaks = match barred {
            true => Speaks::Refuses,
            false => Speaks::ByWhatIsKnown,
        };
        let (it, sees, at) = (met.clone(), sight_of(&met), self.tree.at(met.e));
        let until = Until::Asked(Box::new(move |el| el.variables_wait_for(&it)));
        let out = self.wait_seeing(cx, ty, at, (until, Some(sees)), speaks, move |el, when| {
            let too_soon = when == When::Last && el.ending() == Ending::TooSoon;
            el.in_turn(number, |el| {
                match too_soon.then(|| el.variables_wait_for(&met)).flatten() {
                    Some(open) => Err(el.waits_in_the_end(cx, call, goal, open)),
                    None => el.read_and_make(row),
                }
            })
        });
        out.map(Turn::Done)
    }

    /// The call in hand with its lists read. `unmade`: the call is not made, and these entries are not read again.
    fn read_in_a_row(&mut self, row: &mut Turns, unmade: Option<Vec<TmId>>) -> Res<Rc<Met>> {
        let ((mut met, lists), tried) = (self.call_in_hand(row)?, unmade.is_none());
        let begun = Before {
            mark: met.begun,
            read: self.read.mark(),
            entries: self.tasks.entries.len() as u32,
            forms: self.forms_lifted(),
            given_up: self.jobs_given_up(),
            not_read: self.tasks.not_read.len(),
            passed: self.tasks.passed.len(),
            calls: self.matches.calls_met(),
        };
        let decides = !(self.nothing_open() || self.lists_names_alone(met.call));
        let watched = decides.then(|| self.watch(met.begun));
        let goal = Some(row.goal.ty).filter(|&it| tried && self.first_open(it).is_none());
        self.tasks.lists.push(Lists {
            dropped: !tried,
            notes: Vec::new(),
            checked: unmade.unwrap_or_default(),
            asked: Vec::new(),
            call: met.e,
            cx: row.cx,
            goal,
            tried,
            nested: row.calls[row.next].2,
            begun,
            watched,
            entries: Vec::new(),
            reading: None,
            shown: Vec::new(),
            unsettled: false,
        });
        met.lists = self.tasks.lists.len() as u32;
        let (inside, tactic, from) = (self.in_its_lists(&met), met.tactic(self), met.begun);
        let read = self.in_these_lists(met.place(), |el| match tried {
            true => el.read_lists(inside, &mut met, lists, (tactic.reads, Some(tactic))),
            false => el.by_a_choice([from; 3], |el| {
                el.read_lists(inside, &mut met, lists, (Reads::OfTheRest, None))
            }),
        });
        watched.inspect(|&it| self.is_read_to_its_end(it));
        row.served.extend(met.served.clone());
        row.since = met.read;
        read.map(|()| Rc::new(met))
    }

    /// `f` works on the call of these lists, and what it solves counts as solved by them.
    fn in_these_lists<T>(&mut self, k: usize, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.told.in_hand.replace(self.tasks.lists[k].call);
        let found = match self.tasks.lists[k].watched {
            Some(it) => self.watch_too(it, f),
            None => f(self),
        };
        self.told.in_hand = outer;
        found
    }

    fn read_and_make(&mut self, mut row: Box<Turns>) -> Res<Turn> {
        let form = |t| matches!(self.tree[t], Text::Unfold(..));
        let holds_a_form = self.group_holds(crate::text::UNFOLD)
            && self.find_text(row.calls[row.next].0, form).is_some();
        let alone = holds_a_form && self.nothing_else_is_open();
        row.withdraws = alone.then(|| (self.lifts_mark(), self.told.mark()));
        // (other terms that were woken with the row come after its text)
        let now = self.mark();
        let met = self.before_the_woken([now; 2], |el| el.read_in_a_row(&mut row, None))?;
        let Some(first) = self.in_these_lists(met.place(), |el| el.waits(&met))? else {
            return self.make_in_a_row(row, &met, When::Ready);
        };
        row.withdraws = None;
        let (ty, number) = (row.goal.ty, row.number);
        let go = move |el: &mut El, met: &Rc<Met>, when| {
            row.since = el.mark();
            el.in_turn(number, |el| el.make_in_a_row(row, met, when))
        };
        (self.waits_to_be_made(met, ty, (first, false), go)).map(Turn::Done)
    }

    fn make_in_a_row(&mut self, mut row: Box<Turns>, met: &Rc<Met>, when: When) -> Res<Turn> {
        let k = met.place();
        if self.tasks.lists[k].dropped {
            return self.ends_with_no_term(row, Some(met));
        }
        let (calls, served) = (self.tasks.lists[k].begun.calls, self.tasks.served.len());
        let (mut told, met_later) = (self.calls_that_are_told(calls), self.matches.calls_met());
        // (the entries of a call that is gone past end as dropped text)
        let came = match self.is_gone_past(met) {
            true => Came::Unmade,
            false => self.in_these_lists(k, |el| el.make(met, when))?,
        };
        let (by, heard) = match (came, self.first_no(k).cloned()) {
            (Came::Term(out, ty), _) => return self.has_served(row, met, (out, ty)),
            (_, Some(first)) if self.have_decided_outside(k) => {
                self.drop_lists(&mut row, met)?;
                return Err(self.for_good(&first.met, first.heard));
            }
            (_, Some(first)) if self.has_ended(row.cx).is_none() => (first.met, first.heard),
            (Came::No(heard), None) => (met.clone(), heard),
            _ => return self.ends_with_no_term(row, Some(met)),
        };
        let no = Refused {
            call: met.e,
            met: by,
            heard,
        };
        let own = !no.is_inner();
        if own && self.stops_the_row(met, &no.heard) {
            return self.stops_at(row, no);
        }
        // (what the tactic chose for the blanks of a recursive call is forgotten, and what types forced stays)
        if own && self.matches.calls_met() > calls {
            told.extend(self.calls_that_were_told(met_later));
            let mut here = Set::default();
            self.tree.walk(met.e, |t| here.insert(t));
            told.retain(|it| here.contains(&it.0));
            let stays = |e, tm| told.iter().any(|it| (it.0, it.1) == (e, tm));
            let chosen = |e, tm| here.contains(&e) && !stays(e, tm);
            (self.matches).forget_calls(calls, row.since == met.read, chosen);
            told.iter().for_each(|it| self.are_not_told(it.1, &it.2));
        }
        row.served.extend(served..self.tasks.served.len());
        // (names alone prove nothing at values where the goal fails)
        let values =
            (own && no.heard.goal_fails && row.next >= row.names_after).then(|| no.clone());
        row.refused.push(no);
        self.drop_lists(&mut row, met)?;
        if self.ends_at_a_form(&row, met)? {
            let no = self.as_it_is_told(&row, self.to_be_told(&row), false)?;
            return Err(self.for_good(&no.met, no.heard));
        }
        row.next += 1;
        let Some(no) = values else {
            return Ok(Turn::Next(row));
        };
        self.read_the_later_lists(&mut row)?;
        self.ends_refused(row, no)
    }

    /// The no may turn, or the lists hold what cannot be dropped: a hole, what is not admitted, or a solution.
    fn stops_the_row(&self, met: &Met, heard: &Heard) -> bool {
        heard.rank == No::STANDS
            || heard.open.is_some()
            || self.is_final(heard.answer)
            || self.has_met_a_hole(met)
            || self.lists_what_is_not_admitted(met).is_some()
            || self.have_decided_outside(met.place())
    }

    fn has_met_a_hole(&self, met: &Met) -> bool {
        let mut blanks = (met.begun.blanks..met.read.blanks).map(BlankId);
        self.sketch && blanks.any(|b| self.role(b) == Role::Hole && self.made_by(met, b))
    }

    fn stops_at(&mut self, row: Box<Turns>, no: Refused) -> Res<Turn> {
        let Refused { met, heard, .. } = self.as_it_is_told(&row, no, true)?;
        if !self.sketch {
            return Err(self.for_good(&met, heard));
        }
        self.past_or_refused(row.cx, &met, heard)?;
        self.ends_with_no_term(row, Some(&met))
    }

    /// The lists of a call that was tried end here, and decide nothing outside from now on.
    fn drop_lists(&mut self, row: &mut Turns, met: &Met) -> Res {
        self.drop_what_was_read(row, met)?;
        if met.tactic(self).reads != Reads::OnDemand {
            return Ok(());
        }
        let k = met.place();
        let mut read = take(&mut self.tasks.lists[k].checked);
        for text in take(&mut self.tasks.lists[k].asked) {
            self.leave_undone(met.cx, text, false)?;
            read.push(text);
        }
        self.read_for_the_kernel(row, read)
    }

    fn drop_what_was_read(&mut self, row: &mut Turns, met: &Met) -> Res {
        let served = self.tasks.served.len();
        self.lists_are_dropped(met, row.since)?;
        row.served.extend(served..self.tasks.served.len());
        Ok(())
    }

    /// The readings end, and each entry is owed to the kernel. `since`: the levels from then on are the lists' own.
    fn lists_are_dropped(&mut self, met: &Met, since: Mark) -> Res {
        let (k, mut shown) = (met.place(), Vec::new());
        // (what was open before the lists may have been decided with the terms of their calls)
        let decided = met.outer.iter().any(|&on| !self.still_open(on));
        let tried = self.tasks.lists[k].tried;
        (met.entries().filter(|_| tried)).for_each(|it| self.open_in_value(it.ty, &mut shown));
        let lists = &mut self.tasks.lists[k];
        (lists.dropped, lists.shown) = (true, shown);
        self.in_these_lists(k, |el| {
            // (those of a call that is not made were read as deciding nothing)
            match tried {
                true => el.by_a_choice([met.begun, met.begun, met.read], |el| {
                    el.readings_end(met, false)
                }),
                false => el.readings_end(met, false),
            }?;
            let in_a_proof = el.nos_passed_in(k).find(|it| it.in_a_proof).cloned();
            let bound = in_a_proof.is_none() || el.are_functions_of_their_blanks(met);
            let all = el.over_their_own(met, since)?;
            (all.into_iter()).for_each(|(text, [tm, ty])| el.owe_entry(met, tm, ty, text));
            match in_a_proof.filter(|_| !(bound && el.drop_nothing_of_weight(k))) {
                Some(it) => Err(el.for_good(&it.met, it.heard)),
                None => Ok(()),
            }
        })?;
        if decided {
            self.remarks_of_its_lists(met);
        }
        Ok(())
    }

    fn remarks_of_its_lists(&mut self, met: &Met) {
        let notes = take(&mut self.tasks.lists[met.place()].notes);
        self.remarks(met.cx, notes.into_iter());
    }

    /// What the dropped lists have lifted is withdrawn, if they can go to the kernel now. Else it stays and ends the row, unless something
    /// else was open and an inner no came first.
    fn ends_at_a_form(&mut self, row: &Turns, met: &Met) -> Res<bool> {
        let (begun, first) = (
            self.tasks.lists[met.place()].begun,
            self.first_no(met.place()),
        );
        let read = first.is_some() || self.tasks.not_read.len() == begun.not_read;
        let whole = read && !self.has_a_hole(met.e) && self.nothing_else_is_open();
        let lifted = self.has_lifted_a_form(begun.forms, met.e);
        let Some((lifts, told)) = row.withdraws.filter(|_| whole) else {
            let goes_on = row.withdraws.is_none() && first.is_some_and(|it| !it.lifted);
            return Ok(lifted && !goes_on);
        };
        self.owe_forms(&|el, cx| el.standing(cx).entry > begun.entries)?;
        self.levels_hold(begun.mark)?;
        self.ask_dropped_from(met.owed)?;
        if lifted {
            self.lifts_back_to(lifts);
            self.told.back_to(told);
            self.forget_read(begun.read, Rule::Withdrawn);
            for k in begun.not_read..self.tasks.not_read.len() {
                self.note_as_not_read(self.tasks.not_read[k]);
            }
            // (its recursive calls may name what is withdrawn)
            self.matches.forget_calls(begun.calls, true, |_, _| true);
            (self.tasks.served[met.served.start..].iter_mut()).for_each(|it| it.0 = Val::DEAD);
        }
        Ok(false)
    }

    fn has_served(&mut self, mut row: Box<Turns>, met: &Met, (out, ty): (Out, Val)) -> Res<Turn> {
        let out = match met.goal {
            Some(_) => out,
            None => self.meet(row.cx, met.e, out, ty, row.goal)?,
        };
        self.hover_node(row.cx, met.e, Shows::Checked, out.tm, row.goal.ty);
        self.remarks_of_its_lists(met);
        self.row_ends(row.number, true);
        let at_fault = |it: &&Refused| it.is_inner() || it.heard.rank <= No::AT_FAULT;
        if let Some(it) = row.refused.iter().find(at_fault) {
            let kind = NoteKind::Call(OfACall::PassedOver);
            self.note(self.tree.at(it.call), kind, Vec::new());
        }
        if let Some(reserve) = row.reserve {
            self.leave_in_reserve(row.cx, reserve, row.goal.ty, row.begun)?;
        }
        row.next += 1;
        self.read_the_later_lists(&mut row)?;
        let tm = self.with_the_calls_left(row.cx, row.e, row.served.into_iter(), out.tm);
        Ok(Turn::Done(if tm == out.tm { out } else { Out::term(tm) }))
    }

    fn read_the_later_lists(&mut self, row: &mut Turns) -> Res {
        while row.next < row.calls.len() {
            self.read_for_the_kernel(row, Vec::new())?;
            row.next += 1;
        }
        Ok(())
    }

    /// The lists of the call in hand, but for the entries that are `read`. They end when nothing from outside is open in them.
    fn read_for_the_kernel(&mut self, row: &mut Turns, read: Vec<TmId>) -> Res {
        let met = self.read_in_a_row(row, Some(read))?;
        self.lists_end(&met)?;
        if self.nothing_open() || self.text_waits_for(&met).is_none() {
            return self.drop_what_was_read(row, &met);
        }
        (self.in_these_lists(met.place(), |el| {
            el.lists_end_later(met, Speaks::ByItsMatch)
        }))
        .map(drop)
    }

    /// The wait needs a type, and no term names what stands for it.
    fn lists_end_later(&mut self, met: Rc<Met>, speaks: Speaks) -> Res<Out> {
        self.m.meter.probe();
        let ((ty, it), at) = (self.nothing(), self.tree.at(met.e));
        let (cx, ty, its) = (met.cx, self.eval(met.cx, ty), met.clone());
        let until = Until::Asked(Box::new(move |el| el.text_waits_for(&its)));
        self.wait(cx, ty, at, until, speaks, move |el, when| {
            if when == When::Last && el.ending() == Ending::Matching {
                return el.lists_end_later(met, Speaks::Refuses);
            }
            let now = el.mark();
            el.before_the_woken([met.begun, met.read], |el| el.lists_are_dropped(&met, now))?;
            Ok(Out::term(it.expect("a type")))
        })
    }

    /// In lists: the row's goal has not come, its no was passed, or it needs a missing term. `met`: the call in hand, if its lists have not
    /// ended.
    fn ends_with_no_term(&mut self, mut row: Box<Turns>, met: Option<&Rc<Met>>) -> Res<Turn> {
        self.row_ends(row.number, true);
        if let Some(met) = met {
            self.drop_lists(&mut row, met)?;
            row.next += 1;
        }
        self.read_the_later_lists(&mut row)?;
        let around = self.lists_around(row.cx);
        let tried = around.is_some_and(|k| self.tasks.lists[k].tried);
        match row.reserve {
            Some(text) if tried && !self.has_a_hole(text) => {
                self.leave_undone(row.cx, text, false)?
            }
            Some(text) => return self.check(row.cx, text, row.goal).map(Turn::Done),
            None => {}
        }
        let first = row.calls[0].0;
        Ok(Turn::Done(self.for_no_term(row.cx, first, row.goal.ty)))
    }

    fn ends_refused(&mut self, row: Box<Turns>, no: Refused) -> Res<Turn> {
        if let Some(reserve) = row.reserve {
            self.row_ends(row.number, true);
            return self.check(row.cx, reserve, row.goal).map(Turn::Done);
        }
        let no = self.as_it_is_told(&row, no, true)?;
        if no.heard.broke_off {
            self.tasks.ceilings_passed.push(no.heard.answer);
        }
        self.past_or_refused(row.cx, &no.met, no.heard)?;
        self.ends_with_no_term(row, None)
    }

    /// The first inner no, else the one that says most.
    fn to_be_told(&self, row: &Turns) -> Refused {
        let rank = |it: &&Refused| (!it.is_inner()).then_some(it.heard.rank);
        let least = row.refused.iter().min_by_key(rank);
        least.expect("a call was refused").clone()
    }

    /// The no with its advice, and with a line for each other call that gave up. The row ends.
    fn as_it_is_told(&mut self, row: &Turns, mut no: Refused, advised: bool) -> Res<Refused> {
        if advised && !no.is_inner() {
            self.word(&no.met, &mut no.heard)?;
        }
        self.row_ends(row.number, true);
        if !(no.heard.goal_fails || no.heard.declined) {
            let others = (row.refused.iter()).filter(|it| !it.is_inner() && it.call != no.call);
            let nos = &mut self.tasks.nos;
            let lines = others.filter_map(|it| nos[it.heard.answer as usize].0.gave_up().cloned());
            let lines = Vec::from_iter(lines.map(|it| ("@beside".into(), it)));
            nos[no.heard.answer as usize].0.parts.fields.extend(lines);
        }
        Ok(no)
    }

    /// The calls of a row are made without advice. The no that is told gets it by one more run, which meets a bound again only after the
    /// work of the calls before it.
    fn word(&mut self, met: &Rc<Met>, heard: &mut Heard) -> Res {
        // (there the no may yet be dropped, so the run for words gives the advice)
        let later = !self.wording && (self.standing(met.cx).tried || self.has_turned(met.cx));
        if heard.declined || later || !met.is_closed() {
            return Ok(());
        }
        let no = &self.tasks.nos[heard.answer as usize].0;
        // (if the answers are not kept, the run for words makes the calls again)
        let kept = |it: &Row| Some(it.number) == met.row && it.answers.is_some();
        let wanted = self.wording || self.tasks.rows.iter().any(kept);
        if !(wanted && no.wants_advice()) {
            return Ok(());
        }
        let since = self.tasks.calls_made();
        if no.met_a_bound() {
            self.compute_as_before(met);
        }
        let wanted = (heard.at_last, Wanted::Words);
        let again =
            self.in_these_lists(met.place(), |el| el.ask_the_tactic(met, el.mark(), wanted));
        self.tasks.are_no_cases(since);
        if let Came::No(again) = again?
            && !again.declined
        {
            let (told, shown) = self.tasks.nos[again.answer as usize].clone();
            let (no, its) = &mut self.tasks.nos[heard.answer as usize];
            // (as `Answer::with_the_words_of`)
            if told.at == no.at && (told.code == no.code || !(told.looked || no.looked))
                || no.parts.fields.is_empty()
            {
                (no.kind, no.code, no.at, no.parts) = (told.kind, told.code, told.at, told.parts);
                (*its, heard.notes) = (shown, again.notes);
            }
        }
        Ok(())
    }

    /// The row's machine begins anew, and does the work of the calls before this one.
    fn compute_as_before(&mut self, met: &Rc<Met>) {
        let mut rows = self.tasks.rows.iter();
        let Some(row) = rows.rfind(|it| Some(it.number) == met.row) else {
            return;
        };
        let earlier = row.tasks.iter().take_while(|it| !Rc::ptr_eq(&it.0, met));
        let earlier = earlier.filter(|it| it.0.is_closed());
        let earlier = Vec::from_iter(earlier.cloned());
        self.tactics.row_ends(row.number);
        let trial = self.begin_trial();
        for (met, mut task, handed) in earlier {
            task.stands.seeks = false;
            self.run_the_task(&met, &handed, &task);
        }
        self.drop_trial(trial).does_not_count(Because::ItsNoAlone);
    }

    /// Asked before an inner call is left unmade: with more steps it might have served.
    pub(in crate::task) fn breaks_off_first(&mut self, met: &Rc<Met>) -> Res {
        if met.is_closed()
            && let Some(no) = self.ask_if_it_breaks_off(met)?
        {
            self.past_or_refused(met.cx, met, no)?;
        }
        Ok(())
    }

    /// The no at its ceiling, of a call that may have set one. All else that the run finds is undone.
    pub(in crate::task) fn ask_if_it_breaks_off(&mut self, met: &Rc<Met>) -> Res<Option<Heard>> {
        if self.tree[met.call].options.is_empty() {
            return Ok(None);
        }
        let checked = (met.lists != 0).then(|| self.tasks.lists[met.place()].checked.len());
        let (since, trial) = (self.tasks.calls_made(), self.begin_trial());
        let came = self.ask_the_tactic(met, self.mark(), (false, Wanted::No));
        self.drop_trial(trial).does_not_count(Because::ItsNoAlone);
        checked.inspect(|&had| self.tasks.lists[met.place()].checked.truncate(had));
        match came? {
            Came::No(no) if no.broke_off => Ok(Some(no)),
            _ => {
                self.tasks.are_no_cases(since);
                Ok(None)
            }
        }
    }
}
