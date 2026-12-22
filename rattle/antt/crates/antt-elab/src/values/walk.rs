// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk of [`Reader`] over the forms of values.

use super::calls::is_elim;
use super::lets::{LetsHere, Variables};
use super::proofs::Proofs;
use super::read::*;
use crate::hash::Map;
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{DefId, Ix, MetaId, Name, Tm, TmId};
use antt_text::readback::{Stands, spec_of};
use antt_values::globals::Extension;
use antt_values::{Binder, Kind, Machine, Run, Subst, Tag, Val, View};
use std::collections::{BTreeSet, VecDeque};

/// The parts of a cofibration that have been written, each with its price; and the room of the reading.
type Met<'a> = (Map<Val, (TmId, u64)>, Option<&'a std::cell::Cell<u64>>);

/// Past so many constructors of one field, one inside the other, the reading tries a loop.
const LINKS: u32 = 1 << 12;

/// The parts of a cofibration that have been gone through, with the clauses of those that were met again; and whether one was.
type Listed = (Map<Val, Option<VecDeque<Vec<Val>>>>, bool);

/// A conjunction as it is written, and its solution.
pub(crate) type Clause = (Vec<Val>, Subst);

impl<'h> Reader<'_, 'h> {
    pub(crate) fn quote_in(&mut self, q: Q, v: Val, unf: Unfolding) -> TmId {
        self.with_calls(q, &At::Unknown, v, unf.into()).0
    }

    /// With definitions folded. `solved_except`, `variables`: as in [`How`].
    pub(crate) fn quote_folded(
        &mut self,
        q: Q,
        (ty, v): (Option<Val>, Val),
        solved_except: Option<&[MetaId]>,
        variables: Option<Variables<'_>>,
    ) -> TmId {
        let how = How {
            solved_except,
            variables,
            ..Unfolding::Nothing.into()
        };
        self.with_calls(q, &ty.map_or(At::Unknown, At::Type), v, how)
            .0
    }

    /// The same as a graph, about as large as the value. A form that the type of its place had a hand in writing is written with no help from its place where it is met again.
    pub(crate) fn quote_as_a_graph(&mut self, q: Q, v: Val, unf: How<'_>) -> TmId {
        let written = Written {
            by_places: true,
            ..Written::default()
        };
        self.with_calls(
            q,
            &At::Unknown,
            v,
            How {
                written: Some(&written),
                ..unf
            },
        )
        .0
    }

    /// As a graph, for a caller that asks how a value is written: a λ, a record, a constructor and an `in_s` are read at each place. No hypothesis is written as a call.
    pub(crate) fn quote_to_the_letter(
        &mut self,
        q: Q,
        v: Val,
        kept: &[MetaId],
        (names_through, lets): (Option<&dyn Fn(DefId) -> bool>, Option<LetsHere<'_>>),
    ) -> TmId {
        let written = Written::default();
        let how = How {
            written: Some(&written),
            solved_except: Some(kept),
            names_through,
            variables: lets.map(Variables::OfLets),
            ..Unfolding::Nothing.into()
        };
        self.quote_how(q, v, how)
    }

    /// Through the solutions and the calls that `unf` reads through.
    pub(super) fn read_through(&mut self, v: Val, unf: How<'_>) -> Whnf {
        let through = |r: &mut Self, v| match unf.solved_except {
            Some(kept) => r.through_these(v, kept),
            None => r.force(v),
        };
        let (mut w, mut passed) = (through(self, v), false);
        while let Some(names) = unf.names_through
            && let Some(link) = self.link(w)
        {
            // (What such a definition unfolds to may eliminate another call. If that computes so far that the eliminator fires, what comes of it is written.)
            let fires = |r: &mut Self| link.rest().iter().any(is_elim) && !r.head_form(w.v).stuck();
            passed = names(link.def) || passed && fires(self);
            if !passed {
                break;
            }
            self.step();
            w = self.unfolding(w);
            w = if w.glued || w.v == link.v {
                w
            } else {
                through(self, w.v)
            };
        }
        w
    }

    /// The normal form as it is shown: the own arguments of an eliminator that is stuck are read as they were written.
    pub(crate) fn quote_computed(
        &mut self,
        q: Q,
        v: (Option<Val>, Val),
        calls: &super::calls::WrittenCalls<'_>,
        proofs: Option<&Proofs<'_>>,
    ) -> TmId {
        let own = Written::default();
        let within = (calls.computes_arguments || proofs.is_some()).then(|| Within {
            proofs,
            own: calls.computes_arguments.then_some(&own),
            ..Within::room(u64::MAX)
        });
        let how = How {
            eliminators_as_written: true,
            written_calls: Some(calls),
            within: within.as_ref(),
            ..Unfolding::Everything.into()
        };
        self.quote_whole(q, v, how)
    }

    /// The β-normal form of the closed term `t : ty` under these symbols, with [`LEFT_OUT`] for each value after the first `room`; and whether none was left out.
    /// With `proofs`, these are not computed. To leave a call as it stands, all is computed with calls folded, which is dear. So with `as_data` nothing is folded, and
    /// the answer is `None` unless the value is data, under λs too, with no proof in it.
    pub(crate) fn normal_form(
        &mut self,
        symbols: &[DefId],
        (t, ty): (TmId, TmId),
        room: u64,
        (proofs, as_data): (Option<&Proofs<'_>>, bool),
    ) -> Option<(TmId, bool)> {
        let folded = proofs.is_some() && !as_data;
        (self.m.keeps_folded, self.m.lazily) = (folded, folded);
        self.m.computes_at_length = true;
        let (at, both) = (
            self.holding(symbols),
            super::taken(self.g, self.m, &[t, ty]),
        );
        let ty = self.m.eval_in(at, both[1]);
        let data = proofs.filter(|_| as_data);
        if data.is_some_and(|it| !it.data_holds_none(self, ty)) {
            return None;
        }
        let room = data.filter(|it| it.all_of_data).map_or(room, |_| u64::MAX);
        let within = Within {
            proofs: proofs.filter(|_| folded),
            data_alone: data.map(|_| false.into()),
            // (what is shared is written at each use, and the limit is to bound that)
            price: 1,
            ..Within::room(room.saturating_add(1))
        };
        let how = How {
            within: Some(&within),
            ..Unfolding::Everything.into()
        };
        let v = self.m.eval_in(at, both[0]);
        let read = self.quote_whole(Q::new(0), (Some(ty), v), how);
        let more_than_data = within.data_alone.is_some_and(|it| it.get());
        (!more_than_data).then_some((read, within.room.get() > 0))
    }

    fn quote_whole(&mut self, q: Q, (ty, v): (Option<Val>, Val), how: How<'_>) -> TmId {
        let at = ty.map_or(At::Unknown, At::Type);
        let proofs = how.within.and_then(|it| it.proofs);
        match proofs.filter(|it| it.begins_at(self, q.lvl, |_| ty)) {
            Some(proofs) => proofs.inside(|| self.quote_at_how(q, &at, v, how)),
            None => self.quote_at_how(q, &at, v, how),
        }
    }

    pub(crate) fn quote_how(&mut self, q: Q, v: Val, unf: How<'_>) -> TmId {
        self.quote_at_how(q, &At::Unknown, v, unf)
    }

    pub(crate) fn left_out(&self) -> TmId {
        self.ts.add(Tm::Meta(LEFT_OUT))
    }

    pub(crate) fn quote_at_how(&mut self, q: Q, at: &At<'_>, v: Val, mut unf: How<'_>) -> TmId {
        self.m.meter.probe();
        if let (Some(sharing), false) = (unf.sharing, std::mem::take(&mut unf.in_position)) {
            return self.at_a_position(q, at, v, unf, sharing);
        }
        self.step();
        if self.steps() > q.until {
            return self.left_out();
        }
        if self.m.as_written(v).is_some() {
            return self.cof_within(q, v, unf);
        }
        let v = match (unf.within).map(|within| self.opened_within(q, (at, v), unf, within)) {
            Some(Ok(v)) => v,
            Some(Err(read)) => return read,
            None => v,
        };
        if let Some(room) = match unf.asked {
            Some(asked) => asked.counting.as_ref().map(|_| &asked.room),
            None => unf.written_calls.and_then(|calls| calls.room),
        } && room.replace(room.get().saturating_sub(1)) == 0
        {
            return self.left_out();
        }
        if (unf.asked).is_some_and(|it| it.counting.is_none() && self.tells_nothing(v, it)) {
            return self.ts.add(Tm::Prf);
        }
        let met = unf.written.map(|table| (table, (self.m.open(v), q.lvl)));
        if let Some(&t) = met
            .and_then(|(table, at)| table.terms.borrow().get(&at).copied())
            .as_ref()
        {
            return t;
        }
        let again = met.is_some_and(|(table, at)| table.for_a_place.borrow().contains(&at));
        let at = if again { &At::Unknown } else { at };
        let used_before = unf.written.map(|table| table.by_the_place.get());
        if let Some(x) = self.variable_of_a_let(q, at, v, unf) {
            return x;
        }
        if unf.written_calls.is_some_and(|calls| calls.lets.is_some())
            && let Some(t) = self.a_let(q, at, v, &unf)
        {
            return t;
        }
        // (beneath this value's head nothing stands as this value does, except a Π's result and, in a goal, a Σ's components)
        let as_this = unf;
        unf.calls = unf.calls.map(|_| Stands::Inside);
        let as_it_stands = std::mem::take(&mut unf.as_it_stands);
        let inside = (unf.within.and_then(|it| it.proofs)).map(Proofs::is_inside);
        let w = match (unf.unfolding, unf.written_calls) {
            (Unfolding::Everything, calls) if as_this.calls.is_none() => match calls {
                _ if as_it_stands => self.force_full(v),
                // (a call that stays in a proof)
                Some(_) if inside == Some(true) && v.tag() != Tag::Cell => self.force(v),
                Some(calls) => match self.through_written_calls(q, at, v, unf, calls) {
                    Ok(w) => w,
                    Err(read) => return read,
                },
                None if inside.is_some() => self.force(v),
                None => self.force_full(v),
            },
            (_, calls) => {
                let w = match as_this.calls {
                    Some(stands) => self.simplified(q, v, stands, unf.asked, calls),
                    // (a function of a `where` block computes here)
                    None if q.until < u64::MAX / 4 && self.metas.any_is_solved() => {
                        match self.within((q.until + 1).saturating_sub(self.steps()), |r| {
                            r.read_through(v, unf)
                        }) {
                            Some(w) => w,
                            None => {
                                // (depth shortens an allowance and counts no step, and a cut is known by the steps)
                                let short = (q.until + 1).saturating_sub(self.steps());
                                self.m.meter.tick(super::read::A_STEP * short);
                                return self.left_out();
                            }
                        }
                    }
                    None => self.read_through(v, unf),
                };
                if unf.asked.is_some_and(|asked| asked.own_met.replace(false)) {
                    return self.ts.add(Tm::Prf);
                }
                let calls = calls.filter(|_| unf.asked.is_none());
                let w = match calls.filter(|_| w.glued && as_this.calls.is_none()) {
                    Some(calls) => self.path_that_it_comes_to(w, calls).unwrap_or(w),
                    None => w,
                };
                if let Some(calls) = calls.filter(|_| !as_it_stands)
                    && let Some((read, _)) = self.stuck_as_calls(q, at, w, false, as_this, calls)
                {
                    return read;
                }
                w
            }
        };
        // (a mention that was evaluated once the let's value had been computed is that value)
        if let Some(x) = self.variable_of_a_let(q, at, w.v, unf) {
            return x;
        }
        let t = self.form(q, at, w, (&as_this, &unf));
        let by_its_place = matches!(w.v.tag(), Tag::Lam | Tag::Rec | Tag::Con)
            || matches!(self.m.kind_of(w.v), Some(Kind::ExtLam | Kind::InS));
        if let (Some((table, at)), Some(before)) = (met, used_before) {
            // (a form that types its parts by itself has used nothing of its place)
            if !by_its_place {
                table.by_the_place.set(before);
            }
            if table.by_the_place.get() != before {
                table
                    .for_a_place
                    .borrow_mut()
                    .extend(table.by_places.then_some(at));
            } else if table.by_places || !by_its_place {
                table.terms.borrow_mut().insert(at, t);
            }
        }
        t
    }

    #[inline(never)]
    fn opened_within(
        &mut self,
        q: Q,
        (at, v): (&At<'_>, Val),
        unf: How<'_>,
        within: &Within<'_>,
    ) -> Result<Val, TmId> {
        if let Some(calls) = within.fired {
            return match calls.until.get().is_some_and(|until| self.steps() > until) {
                true => Err(self.left_out()),
                false => self.hypothesis_as_a_call(q, v, unf).map_or(Ok(v), Err),
            };
        }
        self.m.meter.tick_steps(within.price);
        within.room.set(within.room.get().saturating_sub(1));
        if within.room.get() == 0 {
            return Err(self.left_out());
        }
        let Some(proofs) = within.proofs else {
            return Ok(v);
        };
        if proofs.begins_at(self, q.lvl, |r| Proofs::type_of_a_call(r, v)) {
            return Err(proofs.inside(|| self.quote_at_how(q, at, v, unf)));
        }
        let (w, arguments) = proofs.opened(self, q.lvl, v);
        let Some(arguments) = arguments else {
            // (the calls that lead to a stuck value tell how it is shown)
            let by_calls = unf.written_calls.is_some() && !proofs.is_inside();
            return Ok(if by_calls { v } else { w.v });
        };
        let s = self.spine(w.v);
        let proof = proofs.inside(|| self.quote_spine(q, &s, arguments, unf));
        Err(self.quote_frames(q, proof, 0, &s, arguments..usize::MAX, unf))
    }

    fn form(&mut self, q: Q, at: &At<'_>, w: Whnf, (this, unf): (&How<'_>, &How<'_>)) -> TmId {
        let (v, ts) = (w.v, self.ts);
        if let Some(within) = unf.within
            && let Some(more) = &within.data_alone
            && !matches!(v.tag(), Tag::Con | Tag::Con0 | Tag::Rec | Tag::Var)
            && !matches!(self.m.view(v), View::Lam(Binder::Term, _))
            && !Machine::is_literal(v)
        {
            within.room.set(0);
            more.set(true);
            return self.left_out();
        }
        if let (Some(within), Tag::Con | Tag::Rec) = (unf.within, v.tag())
            && within.data_alone.is_some()
        {
            return self.data(q, v, unf, within);
        }
        let form = match self.m.view(v) {
            _ if v.neutral() => {
                let s = self.spine(v);
                if let (Some(Variables::ByPlaces(by)), View::Var(x)) =
                    (unf.variables, self.m.view(s.head))
                    && by.levels.contains(&x)
                {
                    let at = if s.frames.is_empty() {
                        at
                    } else {
                        &At::Unknown
                    };
                    let head = self.written_by_its_caller(q, at, s.head, by);
                    return self.quote_frames(q, head, 0, &s, 0..usize::MAX, *unf);
                }
                let begun = self.begun_by_a_let(q, &s, (this, unf));
                return begun.unwrap_or_else(|| self.quote_spine(q, &s, usize::MAX, *unf));
            }
            View::Con(c, fields) => {
                if let Some(it) = self.literal_at_once(q, v, unf) {
                    return it;
                }
                if self.has_a_share && fields.len() == 1 {
                    self.note_a_successor(self.con(c));
                }
                let links = q.links + u32::from(fields.len() == 1);
                if links > LINKS
                    && let Some(it) = self.links_in_a_loop(q, v, unf)
                {
                    return it;
                }
                let q = Q { links, ..q };
                let one = |(k, x)| self.quote_at_how(q, &at.part(|at| At::Part(at, v, k)), x, *unf);
                let fields = Vec::from_iter(fields.iter().enumerate().map(one));
                return self.constructor_at(self.con(c), &fields);
            }
            View::Rec(labels, fields) => {
                let labels = self.m.terms.labels(labels).iter();
                let one = |(k, (&label, x))| {
                    let (label, part) = (self.name(label), at.part(|at| At::Part(at, v, k)));
                    self.checks_a_field(at, label, unf);
                    (label, self.quote_at_how(q, &part, x, *unf))
                };
                let fields = Vec::from_iter(labels.zip(fields.iter()).enumerate().map(one));
                Tm::Rec(ts.fields(&fields))
            }
            View::Pi(..) => {
                let dom = self.m.pi_dom(v);
                let a = self.quote_how(q, dom, *unf);
                let b = self.codomain(q, v, dom, *this);
                Tm::Pi(self.binder(v), a, b)
            }
            View::Lam(Binder::Term, _) => return self.lambda(q, at, v, unf),
            View::RecTy(labels, types) => {
                let how = if this.calls == Some(Stands::AsAHypothesis) {
                    *unf
                } else {
                    *this
                };
                let (mut q, mut fields, mut earlier) = (q, Vec::new(), Vec::new());
                for (k, &label) in self.m.terms.labels(labels)[..types.len()]
                    .iter()
                    .enumerate()
                {
                    let ty = self
                        .m
                        .entry_type(v, antt_values::FIELDS, k, |_, j| earlier[j]);
                    fields.push((self.name(label), self.quote_how(q, ty, how)));
                    earlier.push(self.m.var(q.lvl as usize, ty));
                    q = q.bind();
                }
                Tm::RecTy(ts.fields(&fields))
            }
            View::Data(..) | View::Record(..) | View::PathCon(..) => {
                return self.quote_apps(q, v, *unf);
            }
            View::Function if self.m.has_lenv(v) && self.m.kind(v) != Kind::Line => {
                let whole = self.m.kind(v) == Kind::Cases;
                let v = if whole { self.m.elim_part(v, None) } else { v };
                return self.quote_apps(q, v, *unf);
            }
            View::Type(l) => Tm::Type(self.level(l)),
            View::Nat(_) | View::Big | View::Char(_) | View::Str => return self.literal(v),
            _ => return self.of_the_cube(q, at, v, *unf),
        };
        ts.add(form)
    }

    /// Constructors and records by a work list, since data can be nested deeper than the stack. Their parts are read with no type.
    #[inline(never)]
    fn data(&mut self, q: Q, whole: Val, unf: &How<'_>, within: &Within<'_>) -> TmId {
        self.m.meter.probe();
        // (with `true`, its parts have been read)
        let (mut todo, mut done) = (vec![(whole, false)], Vec::new());
        while let Some((mut v, read)) = todo.pop() {
            if read {
                let (View::Con(_, parts) | View::Rec(_, parts)) = self.m.view(v) else {
                    unreachable!("data")
                };
                let from = done.len() - parts.len();
                let it = match self.m.view(v) {
                    View::Rec(labels, _) => {
                        let labels = self.m.terms.labels(labels).iter().map(|&it| self.name(it));
                        let fields = Vec::from_iter(labels.zip(done[from..].iter().copied()));
                        self.ts.add(Tm::Rec(self.ts.fields(&fields)))
                    }
                    View::Con(c, _) => self.constructor_at(self.con(c), &done[from..]),
                    _ => unreachable!("data"),
                };
                done.truncate(from);
                done.push(it);
                continue;
            }
            if v != whole {
                self.step();
                v = match self.opened_within(q, (&At::Unknown, v), *unf, within) {
                    Ok(v) => self.head_form(v),
                    Err(left_out) => {
                        done.push(left_out);
                        continue;
                    }
                };
            }
            match (self.literal_at_once(q, v, unf), self.m.view(v)) {
                (Some(it), _) => done.push(it),
                (_, View::Con(_, parts) | View::Rec(_, parts)) => {
                    todo.push((v, true));
                    todo.extend(parts.iter().rev().map(|it| (it, false)));
                }
                // (its variable is named by its type)
                (_, View::Lam(..)) if self.m.is_of_a_rule(self.m.text_in(v)) => {
                    within.room.set(0);
                    within.data_alone.as_ref().inspect(|more| more.set(true));
                    done.push(self.left_out());
                }
                _ => {
                    let w = Whnf { v, glued: false };
                    done.push(self.form(q, &At::Unknown, w, (unf, unf)));
                }
            }
        }
        done[0]
    }

    /// One constructor over itself, which can go on for longer than the stack is deep, where nothing is asked of each link.
    #[inline(never)]
    fn links_in_a_loop(&mut self, q: Q, v: Val, unf: &How<'_>) -> Option<TmId> {
        self.m.meter.probe();
        let plain = unf.unfolding != Unfolding::Everything
            && (unf.within).is_none_or(|it| it.fired.is_some())
            && (unf.asked.is_none() && unf.written_calls.is_none())
            && (unf.calls.is_none() && unf.variables.is_none() && !self.has_a_share);
        let View::Con(c, fields) = self.m.view(v) else {
            return None;
        };
        (plain && fields.len() == 1).then_some(())?;
        let (mut links, mut end) = (1, fields.get(0));
        while self.steps() <= q.until
            && let below = self.read_through(end, *unf).v
            && matches!(self.m.view(below), View::Con(it, _) if it == c)
        {
            self.step();
            (links, end) = (links + 1, self.m.part(below, 0));
        }
        let (con, end) = (self.con(c), self.quote_how(Q { links: 0, ..q }, end, *unf));
        Some((0..links).fold(end, |t, _| self.constructor_at(con, &[t])))
    }

    /// Outside a proof, what comes to a literal is one value: its links are not read, nor a character's proof.
    #[inline(never)]
    fn literal_at_once(&mut self, q: Q, v: Val, unf: &How<'_>) -> Option<TmId> {
        self.m.meter.probe();
        let within =
            (unf.within).filter(|it| it.price > 0 && !it.proofs.is_some_and(Proofs::is_inside))?;
        let View::Con(c, _) = self.m.view(v) else {
            return None;
        };
        let closed = within.data_alone.as_ref().filter(|_| q.lvl == 0);
        let is = |x| self.m.literal_sort(x) == Some(self.m.con_place(c).0);
        let a_number = is(Extension::Nat);
        let a_text = is(Extension::String);
        if !(a_number || a_text || is(Extension::Char) || closed.is_some()) {
            return None;
        }
        match (self.datum(v), closed) {
            (Some(it), _) => Machine::is_literal(it).then(|| self.literal(it)),
            (None, Some(more)) => {
                within.room.set(0);
                more.set(true);
                Some(self.left_out())
            }
            // (links over what is stuck, gone through once; an end that is a literal is read as one)
            (None, None) if a_number || a_text => {
                let (mut links, mut stuck) = (vec![v], 1);
                while let View::Con(_, fields) = self.m.view(links[links.len() - 1])
                    && let Some(below) = fields.iter().last()
                    && links.len() as u64 <= within.room.get()
                {
                    self.step();
                    let first = a_text.then(|| self.datum(fields.get(0)));
                    if first.is_some_and(|it| !it.is_some_and(Machine::is_literal)) {
                        stuck = links.len();
                    }
                    links.push(self.head_form(below));
                }
                if !self.m.is_native(links[links.len() - 1]) {
                    stuck = stuck.max(links.len() - 1);
                }
                let (mut firsts, mut end) = (Vec::new(), v);
                for &link in &links[..stuck] {
                    // (the caller has counted the first; where the room ends, so do the links)
                    if link != v {
                        if within.room.get() <= 1 {
                            break;
                        }
                        self.m.meter.tick_steps(within.price);
                        within.room.update(|it| it - 1);
                    }
                    firsts.push(a_text.then(|| self.quote_how(q, self.m.part(link, 0), *unf)));
                    end = self.m.part(link, usize::from(a_text));
                }
                let (con, end) = (self.con(c), self.quote_how(q, end, *unf));
                let ts = self.ts;
                let link = |t, first: Option<_>| {
                    let fields = Vec::from_iter(first.into_iter().chain([t]));
                    ts.add(Tm::Con(con, ts.args(&fields)))
                };
                Some(firsts.into_iter().rfold(end, link))
            }
            (None, None) => None,
        }
    }

    fn binder(&mut self, closure: Val) -> Name {
        self.name(self.m.terms.binder(self.m.text_in(closure)))
    }

    #[inline(never)]
    fn lambda(&mut self, q: Q, at: &At<'_>, f: Val, computing: &How<'_>) -> TmId {
        // (no clause fires under it)
        if computing
            .asked
            .is_some_and(|asked| asked.counting.is_none())
        {
            return self.ts.add(Tm::Prf);
        }
        // (as an argument it is code that does not run yet, and is read as it was written, unless it states something)
        let states = computing.asked.is_none()
            && computing.calls.is_some()
            && computing
                .written_calls
                .is_some_and(|c| c.statements.is_some())
            && self.is_written_as_a_statement(f);
        let unf = match computing.calls {
            Some(_) => How {
                eliminators_as_written: computing.eliminators_as_written,
                written_calls: computing.written_calls,
                asked: computing.asked,
                ..Unfolding::Nothing.into()
            },
            None => *computing,
        };
        let counts = (unf.asked).is_some_and(|it| it.counting.as_ref().is_some_and(|it| it.get()));
        let pi = self.former(if counts { &At::Unknown } else { at }, &[Kind::Pi]);
        let dom = pi.map_or(Val::NONE, |pi| self.m.pi_dom(pi));
        let table = unf.written.filter(|_| pi.is_some());
        table.inspect(|it| it.by_the_place.update(|n| n + 1));
        let x = self.m.var(q.lvl as usize, dom);
        let under = pi.map_or(At::Unknown, |pi| At::Cod(pi, x));
        let body = self.m.app(f, x);
        let b = match states {
            true => self.a_statement(q, &under, body, (&unf, computing)),
            false => self.quote_at_how(q.bind(), &under, body, unf),
        };
        // (what a Kan operation makes has the name of its type's variable)
        let made = self.m.is_of_a_rule(self.m.text_in(f));
        let name = self.binder(pi.filter(|_| made).unwrap_or(f));
        self.ts.add(Tm::Lam(name, b))
    }

    fn codomain(&mut self, q: Q, pi: Val, dom: Val, unf: How<'_>) -> TmId {
        let dom = self.force(dom).v;
        if let View::ProofSort(face) = self.m.view(dom) {
            return self.quote_under(q.bind(), face, &mut |r, s| {
                let pi = r.m.subst(pi, s);
                let pi = r.m.force(pi);
                let cod = r.m.pi_cod(pi, Val::STAR);
                r.quote_how(q.bind(), cod, unf)
            });
        }
        let x = self.m.variable(q.lvl, dom).1;
        let cod = self.m.pi_cod(pi, x);
        self.quote_how(q.bind(), cod, unf)
    }

    /// A declared constant at arguments.
    #[inline(never)]
    fn quote_apps(&mut self, q: Q, c: Val, unf: How<'_>) -> TmId {
        let (head, args) = self.constant(c);
        let eliminator = self.m.kind(c) == Kind::ElimPart;
        let unf = match eliminator && unf.eliminators_as_written {
            // (nothing fires in it, and nobody reads the term)
            true if unf.asked.is_some() => return head,
            true => unf.for_an_eliminators_own(),
            false => unf,
        };
        // (each motive and case asks for its type, so these are made once, in turn)
        let mut along = eliminator.then(|| self.m.function(c).0);
        (args.iter().zip(0..)).fold(head, |f, (arg, k)| {
            let pi = along.and_then(|ty| self.former(&At::Type(ty), &[Kind::Pi]));
            along = pi.map(|pi| self.m.pi_cod(pi, arg));
            let at = pi.map_or(At::Arg(c, k), |pi| At::Type(self.m.pi_dom(pi)));
            let x = self.quote_at_how(q, &at, arg, unf);
            self.ts.add(Tm::App(f, x))
        })
    }

    /// The head under the first `upto` frames.
    pub(crate) fn quote_spine(&mut self, q: Q, s: &Spine, upto: usize, unf: How<'_>) -> TmId {
        let head = match (self.m.view(s.head), self.reference(s.head)) {
            (View::Var(l), _) => self.variable(q, l),
            (_, Some((d, lv))) => self.quote_def_ref(d, lv),
            _ => self.of_the_cube(q, &At::Unknown, s.head, unf),
        };
        let uncounted = unf.uncounted(self.ts.get(head));
        self.quote_frames(q, head, uncounted, s, 0..upto, unf)
    }

    pub(crate) fn quote_frames(
        &mut self,
        q: Q,
        head: TmId,
        uncounted: u64,
        s: &Spine,
        which: std::ops::Range<usize>,
        unf: How<'_>,
    ) -> TmId {
        // (the frames before `next` are in the term already)
        let (ts, mut next) = (self.ts, 0);
        (which.start..s.frames.len().min(which.end)).fold(head, |t, k| match s.frames[k] {
            _ if k < next => t,
            Frame::Elim(own)
                if let Some((call, took)) =
                    self.eliminator_as_a_call(q, (own, Ok(t)), Some((s, k + 1)), unf) =>
            {
                next = k + 1 + took;
                call
            }
            Frame::App(x) => {
                let u = match uncounted.checked_shr(k as u32).unwrap_or(0) & 1 == 1 {
                    true => ts.add(Tm::Prf),
                    false => self.quote_at_how(q, &s.at(k), x, unf),
                };
                ts.add(Tm::App(t, u))
            }
            Frame::Proj(f) => {
                let f = self.name(f);
                if let Some((hidden, calls)) = unf.checks() {
                    let of = self.stuck_type_under(Val::NONE, s, k);
                    hidden.set(of.is_none_or(|of| self.is_hidden((of, f), calls)));
                }
                ts.add(Tm::Proj(t, f))
            }
            Frame::ExtApp(dims) => {
                let dims = self
                    .m
                    .parts(dims)
                    .from(1)
                    .iter()
                    .map(|r| self.quote_cof(q, r));
                ts.add(Tm::ExtApp(
                    ts.args(&Vec::from_iter([t].into_iter().chain(dims))),
                ))
            }
            // (nothing fires in it; the mark tells a reading that measures that it cannot use the form)
            Frame::Elim(_) if unf.asked.is_some() => ts.add(Tm::App(self.left_out(), t)),
            Frame::Elim(frame) => {
                let own = match unf.sharing {
                    Some(it) => How {
                        sharing: None,
                        written: Some(&it.plain),
                        ..unf
                    },
                    None if unf.eliminators_as_written => unf.for_an_eliminators_own(),
                    None => unf,
                };
                let e = self.eliminator(frame);
                ts.add(Tm::App(self.quote_how(q, e, own), t))
            }
        })
    }

    // The cube.

    /// A dimension or a cofibration.
    pub(crate) fn quote_cof(&mut self, q: Q, c: Val) -> TmId {
        self.cof_within(q, c, Unfolding::Nothing.into())
    }

    fn cof_within(&mut self, q: Q, c: Val, unf: How<'_>) -> TmId {
        let room = unf.within.map(|it| &it.room);
        self.part_of_a_cof(q, c, &mut (Map::default(), room))
    }

    /// A part that is shared is written once, and is paid for at each further use, in steps and in room.
    fn part_of_a_cof(&mut self, q: Q, c: Val, met: &mut Met<'_>) -> TmId {
        if let Some(&(t, took)) = met.0.get(&c) {
            met.1
                .inspect(|room| room.update(|it| it.saturating_sub(took)));
            if met.1.is_some_and(|room| room.get() == 0) {
                return self.left_out();
            }
            self.m.meter.walk(took);
            return t;
        }
        let before = self.m.meter.spent();
        self.m.deeper();
        let (form, [a, b]) = match (self.m.as_written(c), self.m.view(c)) {
            (Some((0, [a, b])), _) if a.atom().is_none() && b.atom().is_some() => (0, [b, a]),
            (Some(it), _) => it,
            (_, View::Eq(a, b)) if a.atom().is_none() => (0, [b, a]),
            (_, View::Eq(a, b)) => (0, [a, b]),
            (_, View::And(a, b)) => (1, [a, b]),
            (_, View::Or(a, b)) => (2, [a, b]),
            (_, it) => {
                let atom = match it {
                    View::Zero => Tm::I0,
                    View::One => Tm::I1,
                    View::Top => Tm::CofTop,
                    View::Bot => Tm::CofBot,
                    View::Dim(l) | View::CofVar(l) => Tm::Var(Ix(q.lvl - 1 - l)),
                    View::Symbol(p) => Tm::CofSym(self.def(antt_values::DefId(p.0))),
                    // (a variable of no known type, or a metavariable)
                    _ => return self.quote_how(q, c, Unfolding::Nothing.into()),
                };
                return self.ts.add(atom);
            }
        };
        let [a, b] = [a, b].map(|it| self.part_of_a_cof(q, it, met));
        let form = [
            Tm::CofEq(a, b),
            Tm::CofAnd(a, b),
            Tm::CofOr(a, b),
            self.ts.get(a),
        ][form as usize];
        let t = self.ts.add(form);
        met.0.insert(c, (t, self.m.meter.spent() - before));
        t
    }

    /// Once a part has been met again, each clause is listed once.
    fn written_clauses(&mut self, c: Val, met: &mut Listed) -> VecDeque<Vec<Val>> {
        self.m.deeper();
        let atoms = |all: &VecDeque<Vec<Val>>| all.iter().map(|it| it.len() as u64).sum::<u64>();
        if let Some(Some(known)) = met.0.get(&c) {
            self.m.meter.tick(atoms(known));
            return known.clone();
        }
        let mut all = match self.m.view(c) {
            View::Top => return [Vec::new()].into(),
            View::Bot => return VecDeque::new(),
            View::Or(a, b) => match [a, b].map(|it| self.written_clauses(it, met)) {
                [a, mut b] if a.len() < b.len() => {
                    a.into_iter().rev().for_each(|it| b.push_front(it));
                    b
                }
                [mut a, b] => {
                    a.extend(b);
                    a
                }
            },
            View::And(a, b) => {
                let [a, b] = [a, b].map(|it| self.written_clauses(it, met));
                let (m, n) = (a.len() as u64, b.len() as u64);
                let more = m.saturating_sub(1) * atoms(&b) + n.saturating_sub(1) * atoms(&a);
                (self.m.meter).tick(more.max(4 * m * n) + atoms(&a) * atoms(&b) / 16);
                let both = |x: &Vec<Val>, y: &Vec<Val>| {
                    Vec::from_iter(
                        x.iter()
                            .chain(y.iter().filter(|it| !x.contains(it)))
                            .copied(),
                    )
                };
                VecDeque::from_iter(a.iter().flat_map(|x| b.iter().map(move |y| both(x, y))))
            }
            _ => return [vec![c]].into(),
        };
        let again = met.0.insert(c, None).is_some();
        met.1 |= again;
        if again || met.1 && all.len() > 1 {
            self.m.meter.tick(atoms(&all));
            let mut once = crate::hash::Set::<BTreeSet<u64>>::default();
            all.retain(|it| once.insert(BTreeSet::from_iter(it.iter().map(|it| it.0))));
            met.0.insert(c, again.then(|| all.clone()));
        }
        all
    }

    /// The clauses that can hold, but for one that entails another.
    pub(crate) fn clauses(&mut self, face: Val) -> Vec<Clause> {
        let mut kept: Vec<Clause> = Vec::new();
        for mut atoms in self.written_clauses(face, &mut Default::default()) {
            self.m.meter.tick(kept.len() as u64);
            atoms.sort_by_key(|it| it.tag() == Tag::Imm);
            // (what is left out, or open, says nothing)
            let known = Vec::from_iter(atoms.iter().copied().filter(|&it| self.m.is_cof(it)));
            let all = (known.iter()).fold(Val::TOP, |all, &it| self.m.cof_and(all, it));
            let Some(s) = self.m.clauses(all).next() else {
                continue;
            };
            // (a symbol counts where it is written)
            let mut holds = |atoms: &[Val], (among, s): (&[Val], _)| {
                let one = |it: &Val| match self.m.view(*it) {
                    View::Symbol(_) => among.contains(it),
                    _ => self.m.subst(*it, s) == Val::TOP,
                };
                atoms.iter().all(one)
            };
            if !kept.iter().any(|it| holds(&it.0, (&atoms, s))) {
                kept.retain(|it| !holds(&atoms, (&it.0, it.1)));
                kept.push((atoms, s));
            }
        }
        kept
    }

    pub(crate) fn quote_clause(&mut self, q: Q, atoms: &[Val]) -> TmId {
        let all = Vec::from_iter(atoms.iter().map(|&it| self.quote_cof(q, it)));
        let all = all.into_iter().reduce(|a, b| self.ts.add(Tm::CofAnd(a, b)));
        all.unwrap_or_else(|| self.ts.add(Tm::CofTop))
    }

    /// Each clause of the face, and what `f` reads under it.
    fn rows(
        &mut self,
        q: Q,
        face: Val,
        f: &mut dyn FnMut(&mut Self, Subst) -> Vec<TmId>,
    ) -> Vec<TmId> {
        let all = self.clauses(face);
        let row = |(atoms, s): Clause| {
            let outside = self.face.0;
            self.face = (self.face.1 + 1, self.face.1 + 1);
            let under = f(self, s);
            self.face.0 = outside;
            match under.is_empty() {
                true => under,
                false => [vec![self.quote_clause(q, &atoms)], under].concat(),
            }
        };
        all.into_iter().flat_map(row).collect()
    }

    fn quote_under(
        &mut self,
        q: Q,
        face: Val,
        f: &mut dyn FnMut(&mut Self, Subst) -> TmId,
    ) -> TmId {
        match self.rows(q, face, &mut |r, s| vec![f(r, s)])[..] {
            [_, one] => one,
            ref rows => self.ts.add(Tm::Sys(self.ts.args(rows))),
        }
    }

    fn partial(&mut self, u: Val, s: Subst) -> Val {
        let u = self.m.subst(u, s);
        self.m.app(u, Val::STAR)
    }

    /// (φ, partial element)…
    fn quote_sys(&mut self, q: Q, ty: Val, faces: Run<'h>, unf: How<'_>) -> TmId {
        let face = |k| {
            self.rows(q, faces.get(k), &mut |r, s| {
                let u = r.partial(faces.get(k + 1), s);
                vec![r.quote_at_how(q, &At::Under(&At::Type(ty), s), u, unf)]
            })
        };
        let rows = Vec::from_iter((0..faces.len()).step_by(2).flat_map(face));
        self.ts.add(Tm::Sys(self.ts.args(&rows)))
    }

    /// A function of a dimension, with what `read` makes of its value at a new one.
    fn line(&mut self, q: Q, line: Val, read: impl FnOnce(&mut Self, Val) -> TmId) -> TmId {
        let (name, there) = (self.m.line_name(line), self.m.app(line, Val::dim(q.lvl)));
        let (name, body) = (self.name(name), read(self, there));
        self.ts.add(Tm::Bind(name, body))
    }

    /// (φ, line)…, each with what `side` reads there.
    fn tubes(
        &mut self,
        (q, unf): (Q, How<'_>),
        ty: Val,
        tubes: Run<'h>,
        side: &dyn Fn(&mut Self, Subst, Val) -> Option<TmId>,
    ) -> Vec<TmId> {
        let mut met = Vec::new();
        let tube = |k| {
            self.rows(q, tubes.get(k), &mut |r, s| {
                // (of two tubes on one clause the first stands)
                let solution = (Vec::from_iter(r.m.entries(s)), r.m.held_by(s));
                if met.contains(&solution) {
                    return Vec::new();
                }
                met.push(solution);
                let (line, ty) = (r.m.subst(tubes.get(k + 1), s), At::Type(ty));
                let read = r.line(q, line, |r, it| {
                    r.quote_at_how(q.bind(), &At::Under(&ty, s), it, unf)
                });
                [read].into_iter().chain(side(r, s, line)).collect()
            })
        };
        (0..tubes.len()).step_by(2).flat_map(tube).collect()
    }

    /// [i, A, B, e]
    fn v_type(&mut self, q: Q, p: Run<'h>, unf: How<'_>) -> [TmId; 4] {
        let zero = self.m.cof_eq(p.get(0), Val::ZERO);
        let a = self.quote_under(q, zero, &mut |r, s| {
            let a = r.partial(p.get(1), s);
            r.quote_how(q, a, unf)
        });
        let b = self.quote_how(q, p.get(2), unf);
        let e = self.quote_under(q, zero, &mut |r, s| {
            let [a, b, e] = [
                r.partial(p.get(1), s),
                r.m.subst(p.get(2), s),
                r.partial(p.get(3), s),
            ];
            let equiv = r.m.equiv_type(a, b);
            r.quote_at_how(q, &At::Type(equiv), e, unf)
        });
        [self.quote_cof(q, p.get(0)), a, b, e]
    }

    #[inline(never)]
    fn of_the_cube(&mut self, q: Q, at: &At<'_>, v: Val, unf: How<'_>) -> TmId {
        let ts = self.ts;
        let form = match self.m.view(v) {
            View::Interval => Tm::IType,
            View::CofSort => Tm::CofType,
            View::Star | View::Nothing => Tm::Prf,
            View::ProofSort(c) => {
                Tm::PrfType(self.cof_within(q, self.m.parts(v).iter().nth(1).unwrap_or(c), unf))
            }
            View::Lam(Binder::Proof(face), _) => {
                let written = self.m.later_in(self.m.scope_of(v), face);
                let face = self.m.force(written);
                let b = self.quote_under(q.bind(), face, &mut |r, s| {
                    let (body, at) = (r.partial(v, s), at.part(|at| At::Under(at, s)));
                    r.quote_at_how(
                        q.bind(),
                        &at.part(|at| At::Applied(at, Val::STAR)),
                        body,
                        unf,
                    )
                });
                Tm::LamP(self.cof_within(q, written, unf), b)
            }
            view @ (View::Lam(..) | View::Function) => {
                let cof = matches!(view, View::Lam(Binder::Cof, _));
                let x = if cof {
                    Val::cof_var(q.lvl)
                } else {
                    Val::dim(q.lvl)
                };
                let body = self.m.app(v, x);
                let b = self.quote_at_how(q.bind(), &at.part(|at| At::Applied(at, x)), body, unf);
                let name = match view {
                    View::Lam(..) => self.binder(v),
                    _ => self.name(antt_values::Name(0)),
                };
                if cof {
                    Tm::CLam(name, b)
                } else {
                    Tm::ILam(name, b)
                }
            }
            View::Ext(n, ..) => {
                let dims = self
                    .m
                    .run_of(&Vec::from_iter((q.lvl..q.lvl + n).map(Val::dim)));
                let (family, faces) = (self.m.family(v, dims), self.m.boundary(v, dims));
                let inner = Q {
                    lvl: q.lvl + n,
                    ..q
                };
                let faces = self.quote_sys(inner, family, faces, unf);
                let body = ts.add(Tm::ExtBody(self.quote_how(inner, family, unf), faces));
                let bind = |b, k| ts.add(Tm::Ext(self.dimension(v, k), b));
                return (0..n as usize).rfold(body, bind);
            }
            View::ExtLam(line) => {
                let (i, own) = (Val::dim(q.lvl), antt_values::Name(self.m.aux(v)));
                let body = self.m.app(line, i);
                let body = self.quote_at_how(q.bind(), &at.part(|at| At::Layer(at, i)), body, unf);
                let made = self.m.dimensions_to_come(line).and_then(|left| {
                    let (mut round, mut k) = (at, 0);
                    loop {
                        if let Some(ty) = self.former(round, &[Kind::Ext]) {
                            let is = self.m.binds(ty) == k + left as usize;
                            return is.then(|| self.dimension(ty, k));
                        }
                        let At::Layer(further, _) = round else {
                            return None;
                        };
                        (round, k) = (further, k + 1);
                    }
                });
                Tm::ExtLam(made.unwrap_or_else(|| self.name(own)), body)
            }
            View::Sub(a, c, _) => {
                let written = self.m.parts(v).iter().nth(3).unwrap_or(c);
                let (ty, c) = (self.quote_how(q, a, unf), self.cof_within(q, written, unf));
                Tm::SubTy(
                    ty,
                    c,
                    self.quote_sys(q, a, self.m.parts(v).to(3).from(1), unf),
                )
            }
            View::InS(a) => Tm::InS(self.quote_at_how(q, &at.part(At::Base), a, unf)),
            View::OutS(a) => Tm::OutS(self.quote_how(q, a, unf)),
            View::Cube(kind) | View::Kan(kind) => self.kan(q, at, (v, kind), unf),
            _ => return self.cof_within(q, v, unf),
        };
        ts.add(form)
    }

    fn dimension(&mut self, ext: Val, k: usize) -> Name {
        let names = self.m.terms.dimensions(self.m.text_in(ext));
        self.name(names.get(k).copied().unwrap_or_default())
    }

    fn kan(&mut self, q: Q, at: &At<'_>, (v, kind): (Val, Kind), unf: How<'_>) -> Tm {
        let (ts, p) = (self.ts, self.m.parts(v));
        let ends = |r: &mut Self, k| vec![r.quote_cof(q, p.get(k)), r.quote_cof(q, p.get(k + 1))];
        let all =
            |r: &mut Self, vs: &[Val]| Vec::from_iter(vs.iter().map(|&x| r.quote_how(q, x, unf)));
        let star = || ts.add(Tm::Prf);
        match kind {
            Kind::V => {
                let [i, a, b, e] = self.v_type(q, p, unf);
                Tm::V(i, a, b, e)
            }
            Kind::VProj => {
                let ty = self.v_type(q, p.from(1), unf);
                Tm::VProj(ts.args(&[&ty[..], &all(self, &[p.get(0)])].concat()))
            }
            Kind::VIn => {
                let ty = self.former(at, &[Kind::V]).map(|ty| self.m.parts(ty));
                let carried = (p.get(3) != Val::NONE).then(|| [0, 3, 4, 5].map(|k| p.get(k)));
                let ty = ty.or_else(|| Some(self.m.run_of(&carried?)));
                let first = match ty {
                    Some(ty) => self.v_type(q, ty, unf),
                    None => [self.quote_cof(q, p.get(0)), star(), star(), star()],
                };
                let zero = self.m.cof_eq(p.get(0), Val::ZERO);
                let u = self.quote_under(q, zero, &mut |r, s| {
                    let a = ty.map_or(Val::NONE, |ty| r.partial(ty.get(1), s));
                    let u = r.partial(p.get(1), s);
                    r.quote_at_how(q, &At::Type(a), u, unf)
                });
                let b = At::Type(ty.map_or(Val::NONE, |ty| ty.get(2)));
                let last = [u, self.quote_at_how(q, &b, p.get(2), unf)];
                Tm::VIn(ts.args(&[&first[..], &last].concat()))
            }
            Kind::Box => {
                let ty = match p.get(3) {
                    Val::NONE => (self.former(at, &[Kind::HComType])).map(|it| (it, 3)),
                    carried => Some((self.m.force(carried), 0)),
                };
                let ty = ty.map(|(it, from)| self.m.parts(it).from(from));
                let a = ty.map_or(Val::NONE, |ty| ty.get(0));
                let first = [ends(self, 0), all(self, &[a])].concat();
                let cap = self.quote_at_how(q, &At::Type(a), p.get(2), unf);
                let sides = self.tubes(
                    (q, unf),
                    Val::NONE,
                    ty.unwrap_or(p.from(3)).from(1),
                    &|r, s, line| {
                        let (side, end) = (r.m.subst(v, s), r.m.subst(p.get(1), s));
                        let ty = r.m.app(line, end);
                        Some(r.quote_at_how(q, &At::Type(ty), side, unf))
                    },
                );
                Tm::Box(ts.args(&[first, vec![cap], sides].concat()))
            }
            Kind::Cap => {
                let first = [ends(self, 1), all(self, &[p.get(3), p.get(0)])].concat();
                let tubes = self.tubes((q, unf), Val::NONE, p.from(4), &|_, _, _| None);
                Tm::Cap(ts.args(&[first, tubes].concat()))
            }
            Kind::HComType | Kind::FHCom | Kind::StuckHCom => {
                let ty = self.m.force(p.get(2));
                let first = [ends(self, 0), all(self, &[ty])].concat();
                let cap = self.quote_at_how(q, &At::Type(ty), p.get(3), unf);
                let tubes = self.tubes((q, unf), ty, p.from(4), &|_, _, _| None);
                Tm::HCom(ts.args(&[first, vec![cap], tubes].concat()))
            }
            Kind::StuckTCoe => {
                let line = self.line(q, p.get(2), |r, sort| {
                    let sort = r.m.force(sort);
                    let (head, params) = (r.constant(sort).0, r.m.params(sort));
                    let one = |f, (x, k)| {
                        ts.add(Tm::App(
                            f,
                            r.quote_at_how(q.bind(), &At::Arg(sort, k), x, unf),
                        ))
                    };
                    spec_of(ts, params.iter().zip(0..).fold(head, one)).expect("a sort")
                });
                let first = [ends(self, 0), vec![line]].concat();
                Tm::TCoe(ts.args(&[first, all(self, &p.from(3).to_vec())].concat()))
            }
            _ => {
                let stuck = kind == Kind::StuckCoe;
                let line = self.line(q, p.get(2), |r, ty| {
                    let ty = if stuck { r.m.force(ty) } else { ty };
                    r.quote_how(q.bind(), ty, unf)
                });
                let source = if stuck {
                    Val::NONE
                } else {
                    self.m.app(p.get(2), p.get(0))
                };
                let (t, e) = (
                    self.quote_at_how(q, &At::Type(source), p.get(3), unf),
                    ends(self, 0),
                );
                if stuck {
                    Tm::Coe(e[0], e[1], line, t)
                } else {
                    Tm::FCoe(e[0], e[1], line, t)
                }
            }
        }
    }
}
