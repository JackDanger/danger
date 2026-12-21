// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms of a term: what it comes to as it computes, and its short form by η.

use super::Cc;
use super::graph::{Id, Met, Place, Root, Shape};
use super::shares::{Bound, SMALL};
use antt_values::{Binder, Machine, Map, Node, Set, Tag, Tm, Val, View};

/// How many times in a row constructors are put in by the short try, and where each time may bring instances.
const IN_A_ROW: u32 = 3;

/// How many times in a row they are put in where nothing waits for them, since a term may equal a constructor over itself.
const UNASKED: u8 = 8;
/// How far the openings of one term are followed before the next has its turn.
const FOLLOWED: u32 = 64;

#[derive(Clone, Default)]
pub struct Forms {
    /// of each term, how many times on the way to it constructors were put in for which nothing waited
    unasked: Vec<u8>,
    /// how far in the order of the terms each kind has come: openings, normal forms
    done: [usize; 2],
    /// terms of which a λ or a record value was kept back, since they were only applied or projected
    kept_back: Set<Id>,
    /// those that have come to stand whole since
    due: Vec<Id>,
    /// λs and record values that may be long forms, and the pairs of a long and a short form, with how many have been joined
    long: Vec<Id>,
    pub by_eta: Vec<[Id; 2]>,
    pub joined_by_eta: usize,
    /// the terms with constructors put in that have been looked at
    tried: Set<Tm>,
    /// those of them that were not computed yet, since that was broken off
    unsettled: Set<Id>,
    /// the terms that have computed to a constructor's application, a literal or a record value
    built_by_computing: Set<Id>,
    /// the terms that have gone on with the constructor for which they waited
    went_on: Set<Id>,
    /// of what was made of them, that for which they waited: if it waits for this again, its forms go on
    made_for: Map<Id, Id>,
    /// the terms that may yet do so, of the first so many in order
    may_go_on: Vec<Id>,
    listed: usize,
    /// of a term, what was last made of it, or the field to which it was joined
    pub went_to: Map<Id, Id>,
    /// the calls whose head forms have been computed
    forced: Set<Id>,
    /// the calls that have been opened, each with what it came to
    opened: Map<Id, Option<Id>>,
    /// of a term whose head form is known, the terms for whose constructors it waits
    waits_on: Map<Id, Vec<Id>>,
}

/// What took too long, which no try undoes.
#[derive(Default)]
pub struct InVain {
    /// the terms whose evaluation was broken off, each with the steps that it had
    broken_off: Map<Tm, u64>,
    /// the values that were not read, and whether in normal form
    unread: Set<(Val, bool)>,
}

/// What holds while constructors are put in once.
#[derive(Default)]
struct Pass {
    /// what is written for a term, as a head or not
    put: Map<(Id, bool), Tm>,
    goes_on_by: Map<Id, Option<Id>>,
    shows: Map<(Id, Id), bool>,
    /// the classes of terms that have gone on, each with the class for which they waited
    served: Set<[Id; 2]>,
}

impl Forms {
    pub fn went_on(&self, n: Id) -> bool {
        self.went_on.contains(&n)
    }

    pub fn is_opened(&self, n: Id) -> bool {
        self.opened
            .get(&n)
            .is_some_and(|it| it.is_some_and(|it| it != n))
    }

    pub fn stands_whole(&mut self, n: Id) {
        if self.kept_back.remove(&n) {
            self.due.push(n);
        }
    }
}

/// Of an eliminator at a call: what it comes to at the call's head form. The forms on the way there are the call's own.
fn past_a_match(m: &mut Machine, whole: Val) -> Option<Val> {
    let (mut frames, mut v) = (Vec::new(), m.open(whole));
    loop {
        frames.push(v);
        v = match m.view(v) {
            View::App(on, _) | View::Proj(on, _) => m.open(on),
            View::Elim(_, on, ..) => break Some(m.force(on)),
            _ => break None,
        };
    }
    .map(|on| (frames.into_iter().rev()).fold(on, |on, frame| m.replay(frame, on)))
}

impl Cc<'_, '_, '_> {
    /// Runs `work` on this share, if some of it is left.
    pub fn on_share<T>(&mut self, share: Bound, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        if self.shares.left(share) == 0 {
            self.shares.met(share);
            return None;
        }
        let from = self.tc.steps();
        let done = work(self);
        self.shares.took(share, self.tc.steps() - from);
        Some(done)
    }

    /// One evaluation, which is broken off in the short try, or where patience has a bound. It must change nothing but values.
    pub fn evaluation<T>(&mut self, n: Id, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let small = self.shares.small.then_some(SMALL);
        let Some(steps) = small.or(self.shares.patience) else {
            return Some(work(self));
        };
        // (what has been broken off is not begun again on as little)
        let t = self.s.graph[n].term;
        let again = (self.in_vain.broken_off.get(&t)).is_none_or(|&at| steps > 2 * at);
        let done = again.then(|| crate::tc::within(self, |cc| cc.tc, steps, work));
        if let Some(None) = done {
            self.in_vain.broken_off.insert(t, steps);
        }
        let done = done.flatten();
        match (&done, small) {
            (Some(_), _) => {}
            (None, Some(_)) => self.shares.ran_out = true,
            (None, None) => self.shares.lost_patience = true,
        }
        done
    }

    /// The terms from `before` on have come of `n`.
    fn came_of(&mut self, n: Id, before: usize, unasked: u8) {
        let all = &mut self.s.forms.unasked;
        all.resize(before.max(all.len()), 0);
        all.resize(self.s.graph.len(), all[n.ix()] + unasked);
    }

    /// Takes `v`, to which the term computes, into sight as one with it. `whole`: in normal form.
    pub fn has_the_form(&mut self, n: Id, v: Val, whole: bool) -> Option<Id> {
        if matches!(v.tag(), Tag::Lam | Tag::Rec) && !self.s.graph[n].whole {
            self.s.forms.kept_back.insert(n);
            return None;
        }
        // (a long form can wait for the means that come later, if there are such)
        let waits = self.shares.small && !self.for_search;
        let most = if waits { SMALL } else { Bound::OneForm.most() };
        let ty = Some(self.ty(n)).filter(|&it| it != Val::DEAD);
        let ty = ty.unwrap_or(Val::NONE);
        let long = self.in_vain.unread.contains(&(v, whole));
        let read = (!long).then(|| self.tc.normal_within(most, self.cx, (v, ty), whole));
        let Some(t) = read.flatten() else {
            if waits && !long {
                self.shares.ran_out = true;
            } else {
                self.in_vain.unread.insert((v, whole));
                self.shares.met(Bound::OneForm);
            }
            return None;
        };
        let place = if self.s.graph[n].whole {
            Place::At(ty)
        } else {
            Place::Head
        };
        let met = if whole { Met::Normal } else { Met::Written };
        let before = self.s.graph.len();
        let form = self.take(t, place, met);
        self.came_of(n, before, 0);
        if self.s.graph.is_built(form) {
            self.s.forms.built_by_computing.insert(n);
        }
        self.computes(n, form);
        Some(form)
    }

    /// A term with constructors put in may compute with no call to open.
    fn settles(&mut self, n: Id) -> Option<Id> {
        self.s.forms.unsettled.contains(&n).then_some(())?;
        let v = self.evaluation(n, |cc| {
            let v = cc.val(n);
            cc.tc.fold_calls(v)
        })?;
        let form = self.has_the_form(n, v, false);
        if form.is_some() || !(self.shares.small && self.shares.ran_out) {
            self.s.forms.unsettled.remove(&n);
        }
        form.filter(|&it| it != n)
    }

    /// Whether it is a call that lacks arguments, by the text of its definition.
    fn lacks_arguments(&mut self, n: Id) -> bool {
        let m = &mut *self.tc.m;
        let (head, args) = m.terms.applied(self.s.graph[n].term);
        let body = (m.terms.def(head)).and_then(|(d, _)| m.body_text(d, self.cx.held()));
        body.is_some_and(|it| m.terms.lams(it).0 as usize > args.len())
    }

    /// Whether the term itself, and not only a part of it, may come to another.
    fn computes_itself(&mut self, n: Id) -> bool {
        let it = &self.s.graph[n];
        if !it.may_compute
            || it.normal == Some(n)
            || matches!(it.shape, Shape::Con(_) | Shape::Rec(_))
        {
            return false;
        }
        if !it.whole && self.lacks_arguments(n) {
            self.s.forms.kept_back.insert(n);
            return false;
        }
        true
    }

    /// The next form of a call.
    pub fn opens(&mut self, n: Id) -> Option<Id> {
        if let Some(&known) = self.s.forms.opened.get(&n) {
            return known;
        }
        if self.s.forms.unsettled.contains(&n) {
            return self.settles(n);
        }
        self.computes_itself(n).then_some(())?;
        let v = self.val(n);
        self.tc.called(v)?;
        let next = self.evaluation(n, |cc| {
            let v = past_a_match(cc.tc.m, v).unwrap_or_else(|| cc.tc.unfolding(v));
            cc.tc.fold_calls(v)
        })?;
        let form = self.has_the_form(n, next, false);
        if form.is_some()
            || !(self.s.forms.kept_back.contains(&n) || self.shares.small && self.shares.ran_out)
        {
            self.s.forms.opened.insert(n, form);
        }
        form
    }

    /// The head form of its value.
    pub fn head_form(&mut self, n: Id) -> Option<Val> {
        let v = self.val(n);
        let head = self.evaluation(n, |cc| cc.tc.m.force(v))?;
        self.s.forms.forced.insert(n);
        Some(head)
    }

    /// Its head form, with the calls in its parts folded.
    pub fn at_its_head(&mut self, n: Id) -> Option<Id> {
        if self.s.forms.unsettled.contains(&n) {
            return self.settles(n);
        }
        self.computes_itself(n).then_some(())?;
        self.val(n).waits().then_some(())?;
        let head = self.head_form(n)?;
        self.has_the_form(n, head, false)
    }

    pub fn normalizes(&mut self, n: Id) -> Option<Id> {
        if let known @ Some(_) = self.s.graph[n].normal {
            return known;
        }
        (self.computes_itself(n) && !self.s.graph.too_long.contains(&n)).then_some(())?;
        let opened = self.s.forms.opened.get(&n).copied().flatten();
        if let Some(end) = opened.filter(|&it| !self.s.graph[it].may_compute) {
            self.s.forms.waits_on.insert(n, Vec::new());
            return Some(*self.s.graph[n].normal.insert(end));
        }
        let v = self.val(n);
        let whole = matches!(self.s.graph[n].shape, Shape::Whole | Shape::Cases(_));
        (whole || v.waits()).then_some(())?;
        let head = self.head_form(n)?;
        let form = self.has_the_form(n, head, true)?;
        self.s.graph[n].normal = Some(form);
        Some(form)
    }

    /// One kind of computing, for each term that has not had it, parts first, until the sides are joined or the share is spent.
    fn each_term(&mut self, kind: usize, share: Bound) -> bool {
        let mut followed = Vec::new();
        loop {
            let next = self.s.graph.order.get(self.s.forms.done[kind]);
            let Some((n, deep)) = followed.pop().or(next.map(|&it| (it, 0))) else {
                return false;
            };
            let work = |cc: &mut Self| match kind {
                0 => cc.opens(n),
                _ => cc.normalizes(n),
            };
            let (ran_out, before) = (self.shares.ran_out, self.s.graph.order.len());
            match self.on_share(share, work) {
                None => return false,
                Some(None) if self.shares.ran_out && !ran_out => return false,
                Some(Some(_)) if self.close() => return true,
                Some(_) => self.s.forms.done[kind] += usize::from(deep == 0),
            }
            if kind == 0 && deep < FOLLOWED {
                let new = self.s.graph.order[before..].iter().rev();
                followed.extend(new.map(|&it| (it, deep + 1)));
            }
            for n in std::mem::take(&mut self.s.forms.due) {
                self.s.graph.order.push(n);
            }
        }
    }

    /// If two constructors of one type have been joined, the laws spare the normal forms. Whether the sides are joined.
    fn two_constructors_clash(&mut self) -> bool {
        let (s, m) = (&self.s, &*self.tc.m);
        if s.laws.on || self.for_search || self.an_entry_waits() {
            return false;
        }
        let constructor = |&n: &Id| match s.graph[n].shape {
            Shape::Con(c) => Some((m.con_ref(c).data, c)),
            _ => None,
        };
        let clash = |class: Id| {
            let mut all = s.classes.built(class).iter().filter_map(constructor);
            (all.next()).is_some_and(|first| all.any(|it| it.0 == first.0 && it != first))
        };
        let mut seen = Set::default();
        let classes = s.classes.met.iter().map(|&it| s.classes.root(it));
        if !classes.filter(|&it| seen.insert(it)).any(clash) {
            return false;
        }
        self.s.laws.on = true;
        self.close()
    }

    /// The three kinds of computing, in order, on what is left of their shares. Whether the sides are joined.
    /// The terms of a new instance get them too.
    pub fn computes_all(&mut self) -> bool {
        loop {
            let before = self.instances();
            if self.computes_in_order() {
                return true;
            }
            if before == self.instances() || self.shares.small && self.shares.ran_out {
                return false;
            }
        }
    }

    fn computes_in_order(&mut self) -> bool {
        let few = self.shares.small || self.an_entry_waits();
        let rounds = if few { IN_A_ROW } else { u32::MAX };
        for round in 0..=rounds {
            let kinds = [Bound::FormsInBetween, Bound::NormalForms]
                .into_iter()
                .zip(0..);
            for (share, kind) in kinds {
                let share = if round == 0 {
                    share
                } else {
                    Bound::ConstructorsPutIn
                };
                if self.seeks_instances() || self.each_term(kind, share) {
                    return true;
                }
                if kind == 0 && self.shares.small && self.two_constructors_clash() {
                    return true;
                }
                let starved = share == Bound::FormsInBetween && self.shares.left(share) == 0;
                if starved && !self.shares.small && self.computes_the_near_sides() {
                    return true;
                }
                if self.shares.small && self.shares.ran_out {
                    return false;
                }
            }
            if round == rounds || self.seeks_instances() {
                break;
            }
            let Some(all) = self.on_share(Bound::ConstructorsPutIn, Self::may_go_on) else {
                break;
            };
            self.folds_literals();
            let hiding = |cc: &mut Self| cc.puts_in_hiding(&cc.s.graph.order.clone());
            if !(self.puts_in(&all) || self.s.classes.waiting() > 0 || hiding(self)) {
                break;
            }
            if self.close() {
                return true;
            }
        }
        self.close()
    }

    /// What is put in the place of a part: the first constructor's application, literal or record value of its class, unless it computes to one.
    /// A constructor's application gives way to a literal alone, on which an operation waits.
    pub fn put_for(&self, n: Id) -> Option<Id> {
        let (graph, mut all) = (&self.s.graph, self.s.classes.built(n).iter().copied());
        match graph[n].shape {
            Shape::Con(_) => all.find(|&it| graph.is_literal(it)),
            _ if graph.is_built(n) || self.s.forms.built_by_computing.contains(&n) => None,
            _ => all.next(),
        }
    }

    /// The term with these in place of its parts; not of one that is applied or projected.
    fn put_in(&mut self, n: Id, done: &mut Map<(Id, bool), Tm>) -> Tm {
        let (mut todo, before) = (vec![((n, true), None)], done.len());
        while let Some((key, parts_done)) = todo.pop() {
            let graph = &self.s.graph;
            let keys = |it: Id| {
                let head = matches!(graph[it].shape, Shape::App | Shape::Proj(_));
                (graph.parts(it).iter().zip(0..)).map(move |(&part, k)| (part, head && k == 0))
            };
            if let Some(it) = parts_done {
                let parts = Vec::from_iter(keys(it).map(|key| done[&key]));
                let same = (keys(it).zip(&parts)).all(|(a, &b)| graph[a.0].term == b);
                let t = match same {
                    true => graph[it].term,
                    false => self.remade(graph[it].shape, &parts, 0),
                };
                done.insert(key, t);
            } else if !done.contains_key(&key) {
                // (what is under way stands as it is, so that a term which equals a constructor over itself has an end)
                done.insert(key, graph[key.0].term);
                let it = self.put_for(key.0).filter(|_| !key.1).unwrap_or(key.0);
                todo.push((key, Some(it)));
                todo.extend(keys(it).map(|key| (key, None)));
            }
        }
        self.tc.spend((done.len() - before) as u64 / 2);
        done[&(n, true)]
    }

    /// The terms that may go on if constructors are put in, the goal's sides first. What does not compute may still show an instance.
    fn may_go_on(&mut self) -> Vec<Id> {
        let (any, graph, forms) = (self.an_entry_waits(), &self.s.graph, &mut self.s.forms);
        let may =
            |n: &&Id| graph[**n].root != Root::Rigid || matches!(graph[**n].shape, Shape::Proj(_));
        (forms.may_go_on).extend(graph.order[forms.listed..].iter().filter(may));
        forms.listed = graph.order.len();
        (forms.may_go_on).retain(|n| !forms.went_on.contains(n));
        let all = if any { &graph.order } else { &forms.may_go_on };
        self.tc.spend(1 + all.len() as u64 / 8);
        [&self.goal.sides[..], all].concat()
    }

    /// Reads fields off record values, and then puts constructors into those of these terms that are stuck. Whether that gave something new.
    pub fn puts_in(&mut self, all: &[Id]) -> bool {
        let read = all.iter().filter(|&&n| self.reads_the_field(n, true));
        let mut gained = read.count() > 0;
        if gained && self.close() {
            return true;
        }
        let mut pass = Pass::default();
        for &n in all {
            let work = |cc: &mut Self| {
                let made = cc.put_into(n, &mut pass)?;
                if cc.goal.sides.contains(&n) {
                    let patience = cc.shares.patience;
                    cc.shares.patience = patience.map(|it| it.max(2 * SMALL));
                    cc.at_its_head(made);
                    cc.shares.patience = patience;
                }
                Some(made)
            };
            match self.on_share(Bound::ConstructorsPutIn, work) {
                Some(Some(_)) if self.goal.sides.contains(&n) && self.close() => return true,
                Some(made) => gained |= made.is_some(),
                None => break,
            }
        }
        gained
    }

    /// The terms for whose constructors it waits first; none if its head form has not been computed.
    pub fn waits_on(&mut self, n: Id) -> Option<Vec<Id>> {
        if let Some(known) = self.s.forms.waits_on.get(&n) {
            return Some(known.clone());
        }
        (!self.s.forms.unsettled.contains(&n)).then_some(())?;
        let v = self.val(n);
        (!v.waits() || self.s.forms.forced.contains(&n)).then_some(())?;
        let m = &mut *self.tc.m;
        let mut v = m.force(v);
        let all = loop {
            m.tick();
            v = match m.view(v) {
                View::App(on, _) | View::Proj(on, _) | View::ExtApp(on, _) | View::OutS(on) => on,
                View::Elim(_, on, ..) => break vec![m.open(on)],
                View::Rigid(_, _, args) if m.is_operation(v) => {
                    let args = args.iter().map(|it| m.open(it));
                    break args
                        .filter(|it| it.neutral() || it.tag() == Tag::Con)
                        .collect();
                }
                _ => break Vec::new(),
            };
            v = m.open(v);
        };
        let (most, mut on) = (Bound::OneForm.most(), Vec::new());
        for v in all {
            if let Some(t) = (self.tc).normal_within(most, self.cx, (v, Val::NONE), false) {
                let it = self.take(t, Place::At(Val::NONE), Met::Written);
                self.s.forms.forced.extend(v.stuck().then_some(it));
                on.push(it);
            }
        }
        self.s.forms.waits_on.insert(n, on.clone());
        Some(on)
    }

    /// Of the terms for which it waits, and for which these wait, the first for which something is put in.
    fn goes_on_by(&mut self, n: Id, pass: &mut Pass) -> Option<Id> {
        self.tc.m.deeper();
        if let Some(&known) = pass.goes_on_by.get(&n) {
            return known;
        }
        let on = self.waits_on(n).unwrap_or_default();
        let at_once = on.iter().copied().find(|&it| self.put_for(it).is_some());
        let by = at_once.or_else(|| on.into_iter().find_map(|it| self.goes_on_by(it, pass)));
        pass.goes_on_by.insert(n, by);
        by
    }

    /// Whether a part of the term is of this class.
    fn shows(&mut self, n: Id, class: Id, pass: &mut Pass) -> bool {
        let (s, before) = (&self.s, pass.shows.len());
        let mut todo = vec![(n, false)];
        while let Some((it, parts_done)) = todo.pop() {
            let mut parts = s.graph.parts(it).iter();
            if parts_done {
                let shows =
                    parts.any(|&it| s.classes.root(it) == class || pass.shows[&(it, class)]);
                pass.shows.insert((it, class), shows);
            } else if !pass.shows.contains_key(&(it, class)) {
                todo.push((it, true));
                todo.extend(parts.map(|&it| (it, false)));
            }
        }
        self.tc.spend((pass.shows.len() - before) as u64 / 2);
        pass.shows[&(n, class)]
    }

    /// The term with constructors put in, if it may compute so, is well typed and new.
    fn put_into(&mut self, n: Id, pass: &mut Pass) -> Option<Id> {
        let (any, it, forms) = (self.an_entry_waits(), &self.s.graph[n], &self.s.forms);
        let has_parts = !self.s.graph.parts(n).is_empty();
        let eliminates = matches!(it.shape, Shape::App | Shape::Proj(_)) && it.root != Root::Rigid;
        (any && has_parts || eliminates).then_some(())?;
        (!forms.went_on.contains(&n)).then_some(())?;
        let known = forms.waits_on.contains_key(&n);
        (any || !known || self.goes_on_by(n, pass).is_some()).then_some(())?;
        let t = self.put_in(n, &mut pass.put);
        (t != self.s.graph[n].term && !self.s.forms.tried.contains(&t)).then_some(())?;
        (any || !self.lacks_arguments(n)).then_some(())?;
        // Of the forms of one term that wait for one thing, the first that shows it is enough, and what was made for it goes on by its forms.
        let mut waited = None;
        if !any && self.waits_on(n).is_some() {
            let by = self.goes_on_by(n, pass)?;
            let had = self
                .s
                .forms
                .made_for
                .get(&n)
                .filter(|_| !self.s.graph.is_built(by));
            let classes = &self.s.classes;
            let both = [n, by].map(|it| classes.root(it));
            let again = had.is_some_and(|&it| classes.same(it, by)) || pass.served.contains(&both);
            if again {
                self.s.forms.went_on.insert(n);
            }
            (!again && self.shows(n, both[1], pass)).then_some(())?;
            waited = Some(both);
        }
        let in_sight = self.s.graph.has(t);
        let often = self.s.forms.unasked.get(n.ix()) >= Some(&UNASKED);
        (waited.is_some() || !often).then_some(())?;
        let made = self.written_anew(n, t, waited.is_none().into())?;
        if let Some(both) = waited {
            pass.served.insert(both);
            self.s.forms.went_on.insert(n);
            self.s.forms.made_for.insert(made, both[1]);
        }
        (!in_sight).then_some(made)
    }

    /// The term with constructors put in, whether it waits for them or not.
    pub fn put_into_any(&mut self, n: Id, done: &mut Map<(Id, bool), Tm>) -> Option<Id> {
        (self.s.forms.unasked.get(n.ix()) < Some(&UNASKED)).then_some(())?;
        let t = self.put_in(n, done);
        (t != self.s.graph[n].term && !self.s.forms.tried.contains(&t)).then_some(())?;
        self.written_anew(n, t, 1)
    }

    /// What the call was opened to.
    pub fn opened(&self, n: Id) -> Option<Id> {
        *self.s.forms.opened.get(&n)?
    }

    /// Takes `t`, which is `n` with equals for parts, into sight if it is well typed.
    fn written_anew(&mut self, n: Id, t: Tm, unasked: u8) -> Option<Id> {
        self.s.forms.tried.insert(t);
        let (from, cx) = (self.tc.steps(), self.cx);
        let at = (!self.tc.m.infers(t)).then(|| self.ty(n));
        let in_sight = self.s.graph.has(t) && at.is_none();
        let typed = self.on_share(Bound::KernelsLook, |cc| match at {
            Some(ty) => ty != Val::DEAD && cc.tc.check(cx, t, ty).is_ok(),
            None => in_sight || cc.tc.infer(cx, t).is_ok(),
        });
        // (the look is no part of the share)
        let looked = self.tc.steps() - from;
        self.shares.gives(Bound::ConstructorsPutIn, looked);
        typed.filter(|&it| it)?;
        let place = match self.s.graph[n].whole {
            true => Place::At(at.unwrap_or(Val::NONE)),
            false => Place::Head,
        };
        let before = self.s.graph.len();
        let made = self.take(t, place, Met::Written);
        self.came_of(n, before, unasked);
        let (graph, new) = (&self.s.graph, self.s.graph.ids().skip(before));
        let matches = |n: &Id| graph[*n].root == Root::Match && graph[*n].shape == Shape::App;
        self.s.forms.unsettled.extend(new.filter(matches));
        self.s.forms.went_to.insert(n, made);
        self.settles(made);
        Some(made)
    }

    /// Joins a projection to the field of a record value that equals what is projected: the first that gives something new, or each.
    pub fn reads_the_field(&mut self, n: Id, first: bool) -> bool {
        let Shape::Proj(label) = self.s.graph[n].shape else {
            return false;
        };
        let (subject, mut gained) = (self.s.graph.parts(n)[0], false);
        for r in self.s.classes.built(subject).to_vec() {
            let Shape::Rec(labels) = self.s.graph[r].shape else {
                continue;
            };
            let Some(k) = self
                .tc
                .m
                .terms
                .labels(labels)
                .iter()
                .position(|&it| it == label)
            else {
                continue;
            };
            let field = self.s.graph.parts(r)[k];
            if !self.s.classes.same(field, n) {
                self.projected(r, k);
                self.s.forms.went_to.insert(n, field);
                gained = true;
                if first {
                    break;
                }
            }
        }
        gained
    }

    pub fn notes_its_short_form(&mut self, n: Id) {
        let graph = &self.s.graph;
        let projection = |it: &Id| matches!(graph[*it].shape, Shape::Proj(_));
        let may = match graph[n].shape {
            Shape::Rec(_) => !graph.parts(n).is_empty() && graph.parts(n).iter().all(projection),
            _ => matches!(self.tc.m.node(graph[n].term), Node::Lam(Binder::Term, _)),
        };
        self.s.forms.long.extend(may.then_some(n));
    }

    fn short_form(&mut self, n: Id) -> Option<Id> {
        let (graph, terms) = (&self.s.graph, self.tc.m.terms);
        if let Shape::Rec(labels) = graph[n].shape {
            let of = graph.parts(graph.parts(n)[0])[0];
            let own =
                |(&it, &l): (&Id, _)| graph[it].shape == Shape::Proj(l) && graph.parts(it)[0] == of;
            (graph.parts(n).iter().zip(terms.labels(labels)).all(own)).then_some(())?;
            return self.at_one_type(n, of).then_some(of);
        }
        let (binders, body) = terms.lams(graph[n].term);
        let (head, args) = terms.applied(body);
        let (front, last) = args.split_at(args.len().checked_sub(binders as usize)?);
        let bound = |(&it, x): (&Tm, u32)| terms.var(it) == Some(x);
        (last.iter().rev().zip(0..).all(bound)).then_some(())?;
        let f = self.tc.app(head, front);
        let depth = self.cx.depth;
        let f = (self.tc.m).moved_by(f, [depth + binders, depth, depth], &|_, _| None)?;
        Some(self.take(f, Place::At(Val::NONE), Met::Written))
    }

    /// Joins the long forms to their short forms. Whether there were any.
    pub fn joins_by_eta(&mut self) -> bool {
        while let Some(n) = self.s.forms.long.pop() {
            let short = self.short_form(n);
            self.s.forms.by_eta.extend(short.map(|it| [n, it]));
        }
        let forms = &mut self.s.forms;
        let from = std::mem::replace(&mut forms.joined_by_eta, forms.by_eta.len());
        for &[a, b] in &forms.by_eta[from..] {
            self.s.classes.join(a, b, super::classes::Why::Computes);
        }
        from < forms.by_eta.len()
    }
}
