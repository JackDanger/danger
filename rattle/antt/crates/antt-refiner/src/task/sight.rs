// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is open in a call's sight: an entry's own blanks, and those from outside, for which it waits.

use super::plain::{
    holds_data, holds_types, is_plainly_a_statement, is_plainly_data, may_hold_data,
};
use super::{Arg, Met, Reading};
use crate::unify::Problem;
use crate::wait::{Ending, Mark, On, Role};
use crate::{Cx, El, Goal, Res};
use antt_tree::call::Form;
use antt_tree::syntax::{CallId, Tm as Text};
use antt_values::{BlankId, Entry, FIRST_BLANK, Map, Open, Set, Tag, Val, View};

/// What text outside the entries names of the blanks that their reading made, each with what must be solved before that changes.
pub type Named = Map<On, On>;

#[derive(Clone, Copy, PartialEq)]
pub enum Door {
    Open,
    NoHypotheses(On),
    NoTerm(On),
}

impl El<'_, '_> {
    /// All that is open, but holes.
    pub(crate) fn open_now(&mut self) -> Vec<On> {
        let (now, mut all) = (self.mark(), Vec::new());
        if self.nothing_open() {
            self.tasks.closed = (now.blanks, now.levels);
            return all;
        }
        let (blanks, levels) = self.tasks.closed;
        let open = |&b: &BlankId| self.is_open(b) && self.role(b) != Role::Hole;
        all.extend(
            (blanks..now.blanks)
                .map(BlankId)
                .filter(open)
                .map(On::Blank),
        );
        let levels = (levels..now.levels).map(|k| FIRST_BLANK + k);
        all.extend(levels.filter(|&p| self.m.level_is_open(p)).map(On::Level));
        all
    }

    /// What is open in the value as it is written, where a variable of the context shows nothing of its type.
    pub(super) fn open_as_read(&mut self, cx: Cx, v: Val, found: &mut Vec<On>) {
        if self.m.open_in(v) != Open::Nothing {
            self.m.meter.walk(cx.depth().into());
            let values = self.m.entries_from(cx.k.env.list, 0).into_iter();
            let variables = values.filter(|v| v.meta() && v.tag() == Tag::Var);
            let mut seen = Set::from_iter(variables.map(|v| v.0));
            let mut all = Vec::new();
            self.m.every_open(v, &mut seen, &mut all);
            found.extend((all.into_iter()).map(|it| it.map_or_else(On::Level, On::Blank)));
        }
    }

    pub(super) fn still_open(&self, on: On) -> bool {
        match on {
            On::Blank(b) => self.is_open(b),
            On::Level(p) => self.m.level_is_open(p),
        }
    }

    /// The blanks that something outside an entry names: they are not the entry's own (s4 §4.13).
    pub(super) fn named_outside(&mut self, met: &Met) -> Named {
        let mut named = Named::default();
        let mut found = Vec::new();
        if !(met.args.iter().flat_map(Arg::readings)).any(|it| it.may_be_open()) {
            return named;
        }
        for &on in &met.outer {
            match on {
                _ if self.still_open(on) => found.push(on),
                On::Blank(b) => {
                    if let Some(v) = self.m.solution(b) {
                        self.open_as_read(met.cx, v, &mut found)
                    }
                }
                On::Level(p) => {
                    let l = self.m.level_param(p);
                    self.open_of_level(l, &mut found)
                }
            }
        }
        named.extend(found.drain(..).map(|on| (on, on)));
        if named.is_empty() {
            return named;
        }
        let waiting = self.still_waiting(met.begun).into_iter();
        let waiting = Vec::from_iter(waiting.map(|it| (it.0, it.3)));
        let mut holding = Vec::new();
        for (what, mut all) in waiting {
            match what {
                Ok(Problem::Pair(p)) => {
                    let values = [p.a, p.b].into_iter().chain(p.ty);
                    values.for_each(|v| self.open_as_read(met.cx, v, &mut all));
                }
                Ok(Problem::Sort(_)) => {}
                Err(levels) => levels.map(|l| self.open_of_level(l, &mut all))[0],
            }
            holding.push(all);
        }
        while let Some((k, by)) = (holding.iter().enumerate())
            .find_map(|(k, all)| Some((k, all.iter().find_map(|on| named.get(on).copied())?)))
        {
            for on in holding.swap_remove(k) {
                named.entry(on).or_insert(by);
            }
        }
        named
    }

    /// Whether the text of this entry, or of an entry inside it, made the blank.
    pub(super) fn made_in(&self, entry: u32, b: BlankId) -> bool {
        self.read_in(entry, self.origin(b).cx)
    }

    pub(super) fn read_in(&self, entry: u32, cx: Cx) -> bool {
        let mut at = self.standing(cx).entry;
        while at > entry {
            at = self.tasks.entries[at as usize - 1].0;
        }
        at == entry
    }

    /// A term of the call has made the blank while it was read, and not what that has woken elsewhere.
    pub(super) fn made_by(&self, met: &Met, b: BlankId) -> bool {
        let mut texts = met.args.iter().flat_map(Arg::readings);
        (met.begun.blanks..met.read.blanks).contains(&b.0)
            && texts.any(|it| self.made_in(it.entry, b))
    }

    /// A hole, or what stands for a term that waits for holes alone.
    pub fn hangs_on_a_hole(&self, on: On) -> bool {
        let (mut work, mut seen) = (vec![on], Set::default());
        while let Some(on) = work.pop() {
            match on {
                _ if !(self.sketch || self.tasks.past_a_no) => return false,
                On::Blank(b) if self.role(b) == Role::Hole => {}
                On::Blank(b) if self.role(b) == Role::StandIn => match self.waits_for(b) {
                    Some(all) if !all.is_empty() => {
                        work.extend(all.into_iter().filter(|&it| seen.insert(it)))
                    }
                    _ => return false,
                },
                _ => return false,
            }
        }
        true
    }

    /// What the open `on`, which the entry names, waits for from outside the entry. None: it is the entry's own, or a hole's.
    pub(super) fn comes_from_outside(&self, it: &Reading, named: &Named, on: On) -> Option<On> {
        let (mut work, mut seen) = (vec![on], Set::default());
        while let Some(on) = work.pop() {
            if !seen.insert(on) || self.hangs_on_a_hole(on) || !self.still_open(on) {
                continue;
            }
            if let Some(&by) = named.get(&on) {
                return Some(by);
            }
            match on {
                _ if self.is_older(it.from, on) => return Some(on),
                On::Blank(b) if !self.made_in(it.entry, b) => return Some(on),
                On::Blank(b) => match self.waits_for(b) {
                    Some(all) => work.extend(all),
                    None => return Some(on),
                },
                On::Level(_) => {}
            }
        }
        None
    }

    /// What a reading names that is open, and what the types of its own blanks name.
    fn open_in_reading(&mut self, met: &Met, it: &Reading, named: &Named) -> Option<On> {
        let (k, mut work, mut seen) = (met.cx.k, Vec::new(), Set::default());
        let t = self.m.zonk(k, it.tm);
        self.all_open(t, &mut work);
        self.open_as_read(met.cx, it.ty, &mut work);
        // (and what waits out of sight: behind another term, or a look-up whose argument types have given)
        for b in (it.from.blanks..it.to.blanks).map(BlankId) {
            match (self.role(b), self.is_open(b)) {
                _ if !self.made_in(it.entry, b) => {}
                (Role::StandIn, true) => work.push(On::Blank(b)),
                (Role::Instance, false) => work.extend(self.waits_for(b).into_iter().flatten()),
                _ => {}
            }
        }
        while let Some(on) = work.pop() {
            if !seen.insert(on) {
                continue;
            }
            if let found @ Some(_) = self.comes_from_outside(it, named, on) {
                return found;
            }
            if let On::Blank(b) = on
                && !self.hangs_on_a_hole(on)
            {
                let (own, ty) = (self.m.row(b).cx, self.m.row(b).ty);
                self.open_as_read(met.cx, ty, &mut work);
                for l in self.parts_from(own, k).unwrap_or(k.depth)..own.depth {
                    if let Entry::Var | Entry::Let = self.m.entry_at(own, l) {
                        self.open_as_read(met.cx, self.m.type_at(own, l), &mut work);
                    }
                }
            }
        }
        None
    }

    /// What a look-up waits for from outside, whose argument the types have decided.
    fn a_look_up_waits(&self, it: &Reading, named: &Named) -> Option<On> {
        let decided = |&b: &BlankId| {
            self.role(b) == Role::Instance && !self.is_open(b) && self.made_in(it.entry, b)
        };
        let all = (it.from.blanks..it.to.blanks).map(BlankId).filter(decided);
        (all.flat_map(|b| self.waits_for(b).unwrap_or_default()))
            .find_map(|on| self.comes_from_outside(it, named, on))
    }

    pub(super) fn goal_is_open(&mut self, met: &Met) -> bool {
        let mut found = Vec::new();
        (met.goal).inspect(|goal| self.open_as_read(met.cx, goal.ty, &mut found));
        found.into_iter().any(|on| !self.hangs_on_a_hole(on))
    }

    /// It rewrites, and nothing is open in its goal and text: it waits for variables alone.
    pub(super) fn lacks_side_conditions_alone(&mut self, met: &Met) -> bool {
        !(met.goes_by_hypotheses(self) || self.goal_is_open(met))
            && self.text_waits_for(met).is_none()
    }

    /// A blank is open in the type of what it rewrites, at the head of an entry's, or, if it goes by the hypotheses, in its text.
    pub(super) fn cannot_work_on_its_text(&mut self, met: &Met) -> bool {
        let mut found = Vec::new();
        for it in &met.args {
            if let Arg::Subject(it) = it {
                self.open_as_read(met.cx, it.ty, &mut found);
            }
        }
        if met.tactic(self).by_hypotheses {
            found.extend(self.text_waits_for(met));
        }
        found.extend(self.an_entry_of_no_known_form(met));
        self.waited_for(found, false).is_some()
    }

    /// A blank from outside is open in an entry that is an equation.
    pub(super) fn has_an_open_equation(&mut self, met: &Met) -> bool {
        let (named, mut found) = (self.named_outside(met), Vec::new());
        for it in met.args.iter().flat_map(Arg::readings) {
            let end = self.under_its_arguments(met.cx, it.ty);
            if let View::Ext(..) = self.m.view(end) {
                found.extend(self.open_in_reading(met, it, &named));
                found.extend(self.a_look_up_waits(it, &named));
            }
        }
        self.waited_for(found, false).is_some()
    }

    /// All that is open in its goal, its text and the variables by which it goes.
    pub(super) fn sees(&mut self, met: &Met) -> Vec<On> {
        self.sees_of(met, true)
    }

    /// `asked`: with the variables for which it has to ask.
    fn sees_of(&mut self, met: &Met, asked: bool) -> Vec<On> {
        let (k, mut found) = (met.cx.k, Vec::new());
        (met.goal).inspect(|it| self.open_in_value(it.ty, &mut found));
        for it in met.args.iter().flat_map(Arg::readings) {
            self.all_open(it.tm, &mut found);
            self.open_in_value(it.ty, &mut found);
        }
        let (named, values) = (self.variables_named(met), met.goes_by_hypotheses(self));
        let named = (0..k.depth)
            .filter(|&l| named[l as usize])
            .map(|l| (l, true));
        let (mut around, entries) = (self.goes_by(met), self.m.all_entries(k));
        around.retain(|_| asked || values || met.tactic(self).sees_all);
        for (l, value) in named.chain(around.into_iter().map(|l| (l, values))) {
            if let (Entry::Var | Entry::Let, ty, v) = entries[l as usize] {
                let both = [ty].into_iter().chain(value.then(|| self.m.peek(v)));
                both.for_each(|v| self.open_in_value(v, &mut found));
            }
        }
        found
    }

    /// The levels of the variables that its goal and its text name.
    fn variables_named(&mut self, met: &Met) -> Vec<bool> {
        let (k, mut named) = (met.cx.k, vec![false; met.cx.depth() as usize]);
        let read = Vec::from_iter(met.args.iter().flat_map(Arg::readings));
        for ty in read.iter().map(|it| it.ty).chain(met.goal.map(|it| it.ty)) {
            let ty = self.m.quote(k, ty);
            self.name_levels(ty, k.depth, &mut named);
        }
        for it in read {
            let tm = self.m.zonk(k, it.tm);
            self.name_levels(tm, k.depth, &mut named);
        }
        named
    }

    /// The first of these for which a call waits.
    fn waited_for(&self, found: Vec<On>, levels: bool) -> Option<On> {
        found.into_iter().find(|&on| match on {
            On::Level(_) => levels,
            On::Blank(_) => !self.hangs_on_a_hole(on),
        })
    }

    /// What the call waits for (s4 §4.13).
    pub(super) fn call_waits_for(&mut self, met: &Met) -> Option<On> {
        if self.nothing_open() {
            return None;
        }
        let mut found = Vec::new();
        (met.goal).inspect(|goal| self.open_as_read(met.cx, goal.ty, &mut found));
        (self.waited_for(found, true))
            .or_else(|| self.text_waits_for(met))
            .or_else(|| self.variables_wait_for(met))
    }

    pub(super) fn text_waits_for(&mut self, met: &Met) -> Option<On> {
        let (named, all) = (self.named_outside(met), met.args.iter());
        let found = all.flat_map(Arg::readings).filter_map(|it| {
            (self.open_in_reading(met, it, &named)).or_else(|| self.a_look_up_waits(it, &named))
        });
        let found = found.collect();
        self.waited_for(found, true)
    }

    /// What is open in the types and values of the variables that the call uses, and is waited for.
    pub(super) fn variables_wait_for(&mut self, met: &Met) -> Option<On> {
        if self.others_read(met.cx, met.call) {
            return self.open_among(met.cx, None, true);
        }
        if met.holds_a_call(self) {
            let open = self.open_among(met.cx, None, true);
            return open.filter(|&on| !self.hangs_on_a_hole(on));
        }
        let (mut used, mut typed) = (self.variables_named(met), Vec::new());
        // (of what proves a side condition the type is all that counts)
        let values = met.goes_by_hypotheses(self) || met.tactic(self).sees_all;
        let entries = self.m.all_entries(met.cx.k);
        for l in self.goes_by(met) {
            match entries[l as usize] {
                (Entry::Let, ty, _) if !values => self.open_in_value(ty, &mut typed),
                _ => used[l as usize] = true,
            }
        }
        let lists = met.listed().next().is_some();
        (self.open_among(met.cx, Some(&used), true))
            .or_else(|| self.waited_for(typed, true))
            .or_else(|| lists.then(|| self.an_open_candidate(met.cx))?)
            .filter(|&on| !self.hangs_on_a_hole(on))
    }

    /// What a task may not do, for what is open.
    pub(super) fn door(&mut self, met: &Met) -> Door {
        if let Some(open) = self.bars_a_term(met) {
            return Door::NoTerm(open);
        }
        let unseen = (self.bars_the_hypotheses(met)).or_else(|| self.bars_side_conditions(met));
        unseen.map_or(Door::Open, Door::NoHypotheses)
    }

    /// A call that may pass over nothing gives a term only if all that it goes by is closed. So does any call in an entry or a try,
    /// but for the cases that are named here.
    fn bars_a_term(&mut self, met: &Met) -> Option<On> {
        if let Some(open) = self.call_waits_for(met)
            && self.passes_over_nothing(met)
        {
            // (one that does not go by the hypotheses has to ask for them; one that sees all need not, and so proves statements alone)
            let named = self.variables_named(met);
            let sees_all = met.goal.filter(|_| met.tactic(self).sees_all);
            let alone = sees_all.is_none_or(|it| is_plainly_a_statement(self.m, met.cx.k, it.ty))
                && self.lacks_side_conditions_alone(met)
                && self.open_among(met.cx, Some(&named), true).is_none();
            if !alone {
                return Some(open);
            }
        }
        // (one that does not match would pass an entry over; if it rewrites in rounds, at any goal)
        let rounds = met.goal.is_some() && met.tactic(self).asks_for_its_goal;
        if (met.tactic(self).asks_for_its_goal || met.tactic(self).passes_over)
            && !(met.tactic(self).matches || self.sketch || self.is_dropped(met.cx))
        {
            let named = self.named_outside(met);
            let all = (met.entries()).filter_map(|it| self.open_in_reading(met, it, &named));
            let all = Vec::from_iter(all);
            let blank = self.waited_for(all.clone(), false).filter(|_| rounds);
            let data = |el: &mut Self, ty| {
                rounds && !is_plainly_a_statement(el.m, met.cx.k, ty)
                    || may_hold_data(el.m, met.cx.k, ty)
            };
            if let open @ Some(_) = self.waited_for(all, true)
                && (blank.is_some() || met.about().is_some_and(|ty| data(self, ty)))
            {
                return blank.or(open);
            }
        }
        if met.tactic(self).passes_over
            && !(self.nothing_open() || self.sketch || self.is_dropped(met.cx))
        {
            if let open @ Some(_) = self.a_term_in_a_type(met) {
                return open;
            }
            // (what is open because a call is barred is passed over by none)
            if let open @ Some(_) = self.a_call_in_sight(met, true)
                && !(met.about()).is_some_and(|ty| is_plainly_a_statement(self.m, met.cx.k, ty))
            {
                return open;
            }
        }
        let here = self.standing(met.cx);
        if here.entry == 0 && !here.reserve {
            return None;
        }
        let (open, it) = (self.call_waits_for(met)?, met.tactic(self));
        let last_term = met.args.iter().any(|it| matches!(it, Arg::Rest)) && !it.by_hypotheses;
        // (its last term may tell the goal, if the tactic does not ask for that)
        if self.goal_is_open(met) {
            return (it.asks_for_its_goal || !last_term).then_some(open);
        }
        // (it uses each equation or refuses, and its last term may tell what is open in them)
        if !(it.matches && last_term) {
            let mut found = Vec::new();
            for read in met.args.iter().flat_map(Arg::readings) {
                self.all_open(read.tm, &mut found);
                self.open_as_read(met.cx, read.ty, &mut found);
            }
            found.retain(|&on| self.is_older(met.begun, on));
            if let Some(open) = self.of_the_text_around(met, found) {
                return Some(open);
            }
        }
        // (it judges what is open from outside, and asks for the hypotheses if it needs them)
        if !it.by_hypotheses {
            return None;
        }
        if let Some(open @ On::Blank(_)) = self.text_waits_for(met) {
            return Some(open);
        }
        self.bars_the_hypotheses(met)
    }

    /// There a call goes by what is known past blanks and levels from outside that text alone.
    fn bars_the_hypotheses(&mut self, met: &Met) -> Option<On> {
        let (here, k, mut found) = (self.standing(met.cx), met.cx.k, Vec::new());
        if here.entry == 0 && !here.reserve || self.nothing_open() {
            return None;
        }
        let (mut used, functions) = (self.variables_named(met), self.functions_around(met.cx));
        let looked_up = Vec::from_iter(self.candidate_levels(met.cx));
        (self.goes_by(met).into_iter().chain(looked_up)).for_each(|l| used[l as usize] = true);
        (functions.iter()).for_each(|it| used[it.1 as usize] = false);
        for l in (0..k.depth).rev().filter(|&l| used[l as usize]) {
            if let Entry::Var | Entry::Let = self.m.entry_at(k, l) {
                let both = [self.m.type_at(k, l), self.m.value_at(k, l)];
                (both.into_iter()).for_each(|v| self.open_in_value(v, &mut found));
            }
        }
        self.of_the_text_around(met, found)
    }

    /// Nor does such a call, or one that rewrites a path or what may hold data (but in a proof), or states a type, seek a side condition while a hypothesis is open.
    fn bars_side_conditions(&mut self, met: &Met) -> Option<On> {
        let dropped = self.is_dropped(met.cx);
        if self.nothing_open() || self.sketch || dropped || met.tactic(self).by_hypotheses {
            return None;
        }
        let open = self.variables_wait_for(met)?;
        let read = (met.goal).is_none_or(|it| {
            self.ends_in_a_path(met.cx, it.ty)
                || self.may_be_data(met.cx, it.ty)
                || may_hold_data(self.m, met.cx.k, it.ty) && !self.no_value_turns_on(met.cx, it.ty)
        });
        if read || self.passes_over_nothing(met) {
            return Some(open);
        }
        // (nor does any other, past the term of a call that waits)
        self.a_call_in_sight(met, false)
    }

    /// What stands, in the type of an entry or subject that is no equation, for a term that waits outside the call: no comparison of the task
    /// would wait for it.
    fn a_term_in_a_type(&mut self, met: &Met) -> Option<On> {
        // (such a tactic uses an entry that is an equation or refuses, or `bars_a_term` has looked at it)
        let uses = met.tactic(self).asks_for_its_goal || met.tactic(self).by_hypotheses;
        let mut found = Vec::new();
        for it in met.args.iter().flat_map(Arg::readings) {
            if !(uses && self.ends_in_a_path(met.cx, it.ty)) {
                self.open_in_value(it.ty, &mut found);
            }
        }
        found.retain(|&on| {
            matches!(on, On::Blank(b) if self.role(b) == Role::StandIn && !self.made_by(met, b))
        });
        self.waited_for(found, false)
    }

    /// What stands for the term of a call that waits outside this one; `barred`: at data, where it can only be refused so far.
    fn a_call_in_sight(&mut self, met: &Met, barred: bool) -> Option<On> {
        let (mut work, mut seen) = (self.sees_of(met, !barred), Set::default());
        while let Some(on) = work.pop() {
            if let (On::Blank(b), true) = (on, seen.insert(on)) {
                let text = self.origin(b).text.map(|t| self.tree[t]);
                let waits = self.will_be_filled(b) && self.behind(b).is_none();
                let (cx, ty) = (self.origin(b).cx, self.m.row(b).ty);
                if waits
                    && matches!(text, Some(Text::Call(_)))
                    && !self.made_by(met, b)
                    && (!barred
                        || self.can_only_refuse(b)
                            && self.m.open_in(ty) == Open::Nothing
                            && self.may_be_data(cx, ty))
                {
                    return Some(on);
                }
                work.extend(self.waits_for(b).unwrap_or_default());
            }
        }
        None
    }

    /// The first of these that the entry or the try has made in which the call stands.
    fn of_the_text_around(&self, met: &Met, mut found: Vec<On>) -> Option<On> {
        let mut entry = self.standing(met.cx).entry;
        let row = |entry: u32| self.tasks.entries.get((entry as usize).wrapping_sub(1));
        while let Some(&(outer @ 1.., ..)) = row(entry) {
            entry = outer;
        }
        let trying = self.is_trying();
        found.retain(|&on| match on {
            On::Blank(b) => entry != 0 && self.made_in(entry, b) || trying && !self.m.is_frozen(b),
            On::Level(p) => match row(entry) {
                Some(it) => (it.2..it.3).contains(&(p - FIRST_BLANK)),
                None => trying && !self.m.level_is_frozen(p),
            },
        });
        self.waited_for(found, true)
    }

    /// What is open in the types and values of these variables, or of any but those of the functions in hand.
    fn open_among(&mut self, cx: Cx, these: Option<&[bool]>, levels: bool) -> Option<On> {
        let functions = self.functions_around(cx);
        let asked =
            |l: u32| these.is_none_or(|it| it[l as usize]) && functions.iter().all(|it| it.1 != l);
        let entries = self.m.all_entries(cx.k);
        (0..cx.depth()).rev().find_map(|l| {
            let (kind, ty, v) = entries[l as usize];
            (matches!(kind, Entry::Var | Entry::Let) && asked(l)).then_some(())?;
            let (v, mut found) = (self.m.peek(v), Vec::new());
            self.open_in_value(ty, &mut found);
            self.open_in_value(v, &mut found);
            self.waited_for(found, levels)
        })
    }

    /// A comparison in the entry waits for a blank outside the call.
    pub(super) fn meets_what_is_open(&mut self, it: &Reading, named: &Named) -> bool {
        let guards = (it.from.blanks..it.to.blanks).map(BlankId);
        let guards = guards.filter(|&b| self.is_open(b) && self.behind(b).is_some());
        let found = guards.filter_map(|b| self.comes_from_outside(it, named, On::Blank(b)));
        self.waited_for(found.collect(), false).is_some()
    }

    pub fn is_of_an_entry(&self, b: BlankId) -> bool {
        !self.tasks.standing.is_empty() && self.in_an_entry(self.origin(b).cx)
    }

    /// The blank is of an entry of a call and is gone when the call is made, while the hole stands outside that entry: so the blank may
    /// take the hole, which is told nothing by it.
    pub fn ends_before(&self, b: BlankId, hole: BlankId) -> bool {
        // (once the calls have been told of, no entry is left)
        if self.tasks.standing.is_empty() {
            return false;
        }
        let entry = self.standing(self.origin(b).cx).entry;
        entry > 0 && !self.made_in(entry, hole)
    }

    /// The term behind it waits, among others, for a hole outside its entry.
    pub(super) fn waits_for_a_hole_too(&self, b: BlankId) -> bool {
        let entry = self.standing(self.origin(b).cx).entry;
        let outside = |on| matches!(on, On::Blank(it) if !self.made_in(entry, it));
        let mut all = self.waits_for(b).into_iter().flatten();
        self.behind(b).is_some() && all.any(|on| self.hangs_on_a_hole(on) && outside(on))
    }

    /// Its term is kept, in a group with no hole, and may be another if the call sees more.
    pub(super) fn passes_over_nothing(&mut self, met: &Met) -> bool {
        let it = met.tactic(self);
        let data = |el: &mut Self, ty: Val| match it.by_hypotheses {
            true => el.may_be_data(met.cx, ty),
            false => is_plainly_data(el.m, met.cx.k, ty),
        };
        let about = met.about();
        !(self.sketch || it.chooses_nothing || self.is_dropped(met.cx))
            && it.form == Form::Task
            && (!it.passes_over || about.is_some_and(|ty| data(self, ty)))
    }

    fn may_be_data(&mut self, cx: Cx, ty: Val) -> bool {
        let end = self.under_its_arguments(cx, ty);
        let counts = match self.m.view(end) {
            View::Rigid(..) => false,
            // (a path between types, or between what holds types, carries values)
            View::Ext(1, ..) => holds_types(self.m, cx.k, ty, &mut 64),
            _ => end.stuck(),
        };
        counts || holds_data(self.m, cx.k, ty)
    }

    /// What a call waits for before its text is read.
    pub(super) fn holds_up_its_text(
        &mut self,
        cx: Cx,
        call: CallId,
        goal: Option<Goal>,
    ) -> Option<On> {
        if self.nothing_open() || !self.others_read(cx, call) {
            return None;
        }
        let (asks, mut found) = (self.tactic_of(call)?.asks_for_its_goal, Vec::new());
        (goal.filter(|_| !asks)).inspect(|it| self.open_as_read(cx, it.ty, &mut found));
        (self.waited_for(found, true)).or_else(|| self.open_among(cx, None, true))
    }

    /// What waits in the call's text for something outside it has its last word before the call.
    pub(super) fn last_words_inside(&mut self, met: &Met) -> Res {
        let named = self.named_outside(met);
        let tells = met.tactic(self).matches && met.args.iter().any(|it| matches!(it, Arg::Rest));
        for it in met.args.iter().flat_map(Arg::readings) {
            let mut next = it.from.blanks;
            // (a last word may leave a new term waiting)
            while next < self.mark().blanks {
                let b = BlankId(next);
                let stands = self.role(b) == Role::StandIn && self.is_open(b);
                let stands = stands && self.made_in(it.entry, b);
                // (the last term may tell what it waits for)
                let stands = stands && !(tells && self.can_only_refuse(b));
                if stands && self.comes_from_outside(it, &named, On::Blank(b)).is_some() {
                    self.its_last_word(b, Ending::Text)?;
                }
                next += 1;
            }
        }
        Ok(())
    }

    /// The blanks so far, by the entry of this call in which each was made.
    fn made_by_each(&self, met: &Met) -> Map<u32, Vec<BlankId>> {
        let mut all = Map::from_iter(met.entries().map(|it| (it.entry, Vec::new())));
        let from = met
            .entries()
            .map(|it| it.from.blanks)
            .min()
            .unwrap_or(u32::MAX);
        for b in (from..self.mark().blanks).map(BlankId) {
            let mut at = self.standing(self.origin(b).cx).entry;
            while at > 0 && !all.contains_key(&at) {
                at = self.tasks.entries[at as usize - 1].0;
            }
            all.get_mut(&at).into_iter().for_each(|it| it.push(b));
        }
        all
    }

    /// The task has ended: what the entries' reading has left open is gone, but what is named outside or by the answer, or hangs on a hole.
    /// `for_good`: what is kept outlives the calls around too.
    pub(super) fn own_are_gone(
        &mut self,
        met: &Met,
        since: Mark,
        (mut kept, for_good): (Vec<On>, bool),
    ) -> Res {
        if self.nothing_open() {
            return Ok(());
        }
        self.owe_forms(&|el, cx| met.entries().any(|it| el.read_in(it.entry, cx)))?;
        let (named, now, mut gone) = (self.named_outside(met), self.mark(), Vec::new());
        let made = self.made_by_each(met);
        let made_in = |it: &Reading| {
            let (all, from) = (made.get(&it.entry).into_iter().flatten(), it.from.blanks);
            all.copied().filter(move |b| b.0 >= from)
        };
        for it in met.entries().filter(|it| it.may_be_open()) {
            let blanks = made_in(it).map(On::Blank);
            let levels = (it.from.levels..it.to.levels).chain(since.levels..now.levels);
            let all = blanks.chain(levels.map(|k| On::Level(FIRST_BLANK + k)));
            let own = |&on: &On| {
                self.still_open(on)
                    && !self.hangs_on_a_hole(on)
                    && self.comes_from_outside(it, &named, on).is_none()
            };
            gone.extend(all.filter(own));
            let bound = self.seen(met, it, &named).own.levels;
            gone.extend(bound.into_iter().map(On::Level));
        }
        // (a term that will still come may name all that its entry has made)
        let may_go = Set::from_iter(gone.iter().copied());
        for it in met.entries().filter(|it| it.may_be_open()) {
            let stays = |b| !may_go.contains(&On::Blank(b)) || kept.contains(&On::Blank(b));
            let comes = |b| self.is_open(b) && self.will_be_filled(b);
            if made_in(it).any(|b| comes(b) && stays(b)) {
                let its = |&&on: &&On| match on {
                    On::Blank(b) => self.made_in(it.entry, b),
                    On::Level(p) => p - FIRST_BLANK >= it.from.levels,
                };
                kept.extend(gone.iter().filter(its));
            }
        }
        let (mut work, mut kept, mut staying) = (kept, Set::default(), Vec::new());
        while let Some(on) = work.pop() {
            let new = kept.insert(on);
            staying.extend(new.then_some(on));
            if let (On::Blank(b), true) = (on, new) {
                self.open_in_value(self.m.row(b).ty, &mut work);
                work.extend(self.waits_for(b).unwrap_or_default());
            }
        }
        if for_good {
            (self.tasks.obligations).extend(gone.iter().filter(|on| kept.contains(on)));
        }
        self.m.meter.walk(self.tasks.obligations.len() as u64);
        staying.extend(&self.tasks.obligations);
        if self.sketch {
            let all = self.belonging_to_holes(met.begun);
            let theirs = Set::from_iter(all.iter().map(|it| it.0));
            // (and the terms that wait for nothing else)
            let left = |on: &On| theirs.contains(on) || self.hangs_on_a_hole(*on);
            let waits = |on: &&On| match **on {
                On::Blank(b) if self.role(b) == Role::StandIn => {
                    (self.waits_for(b)).is_some_and(|all| !all.is_empty() && all.iter().all(left))
                }
                _ => false,
            };
            staying.extend(gone.iter().filter(waits));
            staying.extend(all.iter().map(|it| it.0));
        }
        kept.extend(staying.iter().copied());
        gone.retain(|on| !kept.contains(on));
        if gone.is_empty() {
            return Ok(());
        }
        self.owe_calls(&gone);
        // (and with them what names them)
        let is_gone = Set::from_iter(gone.iter().copied());
        let (mut named, names) = (named, |all: Vec<On>| {
            all.iter().any(|on| is_gone.contains(on))
        });
        named.extend(staying.into_iter().map(|on| (on, on)));
        let mut solved = Vec::new();
        for it in met.entries().filter(|it| it.may_be_open()) {
            self.owed_over_its_own(met, it, &named)?;
            for b in made_in(it) {
                if let Some(v) = self.m.solution(b) {
                    let mut open = Vec::new();
                    self.open_in_value(v, &mut open);
                    solved.extend(names(open).then_some(On::Blank(b)));
                }
            }
        }
        let in_a_term = |el: &mut Self, t| {
            let mut open = Vec::new();
            el.all_open(t, &mut open);
            names(open)
        };
        for k in met.served.start..self.tasks.served.len() {
            if in_a_term(self, self.tasks.served[k].1) {
                self.tasks.served[k].0 = Val::DEAD;
            }
        }
        self.forms_go_with(&gone, &|el, cx| {
            met.entries().any(|it| el.read_in(it.entry, cx))
        });
        self.give_up(&[gone, solved].concat());
        Ok(())
    }
}
