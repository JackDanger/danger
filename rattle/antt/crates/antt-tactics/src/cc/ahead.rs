// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the goal's sides need is computed ahead of the rest, once the short try has run out; and the sides as wholes.

use super::Cc;
use super::graph::{Id, Shape};
use super::means::Came;
use super::shares::Bound;
use antt_values::{Map, Set};
use std::collections::VecDeque;

/// The steps of head forms, and of reading from the outside in.
const AT_THE_HEADS: u64 = 100_000;
const OUTSIDE_IN: u64 = 500_000;
/// What one evaluation may take at first, and then, before other equations are looked at.
const PATIENCE: [u64; 2] = [2_000, 16_000];
/// After so many openings in a row a call is computed to its head form.
const OPENINGS: u32 = 16;

#[derive(Default)]
struct Needs {
    /// Calls are opened one at a time, and arguments are held against those of a like head. Else head forms alone count.
    stepwise: bool,
    /// pairs that should be joined
    pairs: Vec<[Id; 2]>,
    /// pairs with one head, one of each class of such a pair
    alike: Vec<[Id; 2]>,
    /// each pair that has been among these, with whether it was for its head
    paired: Set<([Id; 2], bool)>,
    /// the pairs of classes whose members have been compared, each with its size
    looked_at: Set<[(Id, u32); 2]>,
    /// members of the classes whose terms are computed
    classes: Vec<Id>,
    /// their terms, each with the openings that led to it
    known: Map<Id, u32>,
    queue: VecDeque<Id>,
    /// those that wait for a constructor or a record value
    stuck: Vec<Id>,
    /// those that took too long: for the goal, and beside it
    put_off: [Vec<Id>; 2],
    /// the sides of equations with their forms; those of the goal, also with constructors put in
    written: Set<Id>,
    own: Set<Id>,
    /// of each class, how many members it had when they were last gone through
    sizes: Map<Id, u32>,
    /// what is computed now is the side of an equation that the goal has not asked for
    beside: bool,
}

impl Needs {
    fn wants(&mut self, pair: [Id; 2]) {
        if self.paired.insert((pair, false)) {
            self.pairs.push(pair);
            self.classes.extend(pair);
        }
    }

    fn meets(&mut self, n: Id, openings: u32) {
        if !self.known.contains_key(&n) {
            self.known.insert(n, openings);
            self.queue.push_back(n);
        }
    }
}

impl Cc<'_, '_, '_> {
    /// The fields, the laws, and head forms. Whether the sides are joined.
    pub fn ahead(&mut self) -> bool {
        self.shares.anew(false);
        self.takes_the_fields();
        self.s.laws.on = true;
        self.folds_literals();
        self.close() || self.by_need(false, AT_THE_HEADS, self.for_search)
    }

    /// The same ahead of the whole shares, for the sides whose head forms took too long. A part of such a side may take longer yet.
    pub fn ahead_at_length(&mut self) -> bool {
        self.shares.ran_out && !self.an_entry_waits() && self.by_need(false, AT_THE_HEADS, true)
    }

    /// One opening at a time, from the goal's sides inward.
    pub fn outside_in(&mut self) -> Result<(), Came> {
        self.tries_aside(OUTSIDE_IN, |cc| cc.by_need(true, OUTSIDE_IN, false))
    }

    /// Computes what the goal needs, then the sides of other equations, the cheap first.
    /// `at_length`: at the last, no bound breaks off a side that is written.
    fn by_need(&mut self, stepwise: bool, steps: u64, at_length: bool) -> bool {
        let mut needs = Needs {
            stepwise,
            ..Needs::default()
        };
        needs.wants(self.goal.sides);
        needs.own.extend(self.goal.sides);
        (needs.written).extend(self.s.equations.iter().flat_map(|it| it.sides));
        let (until, mut turn) = (self.tc.steps() + steps, 0);
        let (mut projected, mut others, mut listed) = (None, Vec::new(), 0);
        let mut last = 0..1 + usize::from(at_length);
        let joined = loop {
            let left = until.saturating_sub(self.tc.steps());
            let shared = left / (1 + needs.queue.len().min(2) as u64 / 2);
            self.shares.patience = Some(PATIENCE.get(turn).map_or(shared, |&it| it.min(left)));
            if self.close() {
                break true;
            } else if left == 0 {
                self.shares.ran_out = true;
                break false;
            } else if let Some(n) = needs.queue.pop_front() {
                let written = needs.written.contains(&n) || needs.own.contains(&n);
                if at_length && turn == PATIENCE.len() && written {
                    self.shares.patience = None;
                }
                self.computes_for(&mut needs, n);
            } else if self.follows_up(&mut needs) {
            } else if let Some(n) = projected
                .get_or_insert_with(|| self.projected_in_the_goal())
                .pop()
            {
                needs.classes.push(n);
            } else if turn == 0 && !needs.put_off[0].is_empty() {
                turn = 1;
                needs.queue.extend(needs.put_off[0].drain(..));
            } else if let Some(n) = others.pop() {
                (turn, needs.beside) = (turn.max(1), true);
                needs.written.insert(n);
                needs.meets(n, 0);
            } else if listed < self.s.equations.len() {
                (listed, others) = (self.s.equations.len(), self.other_sides(!stepwise));
                others.retain(|it| !needs.known.contains_key(it));
            } else if at_length && !std::mem::replace(&mut self.shares.reads_long_types, true) {
            } else if let Some(k) = last.next() {
                (turn, needs.beside) = (2, k == 1);
                needs.queue.extend(needs.put_off[k].drain(..));
            } else {
                break false;
            }
        };
        self.shares.patience = None;
        self.shares.ran_out |= needs.put_off.iter().any(|it| !it.is_empty());
        joined || {
            let all = self.projected_in_the_goal();
            all.into_iter()
                .for_each(|n| _ = self.reads_the_field(n, true));
            self.close()
        }
    }

    /// The term's next form; if it has none, what it waits for is needed.
    fn computes_for(&mut self, needs: &mut Needs, n: Id) {
        let openings = needs.known[&n];
        self.shares.lost_patience = false;
        // (what names no variable waits for nothing, and is computed to its end)
        let closed = self.tc.m.terms.loose(self.s.graph[n].term) == 0;
        let opens = needs.stepwise && openings < OPENINGS && !closed;
        let form = match opens || self.s.forms.is_opened(n) {
            true => self.opens(n).filter(|&it| it != n),
            false => None,
        };
        let form = match form {
            None if self.shares.lost_patience => None,
            None if closed => self.normalizes(n).or_else(|| self.at_its_head(n)),
            None => self.at_its_head(n),
            form => form,
        };
        if self.shares.lost_patience {
            return needs.put_off[usize::from(needs.beside)].push(n);
        }
        let form = form.filter(|&it| it != n);
        form.into_iter()
            .for_each(|it| needs.meets(it, openings + 1));
        for it in [&mut needs.written, &mut needs.own] {
            it.extend(form.filter(|_| it.contains(&n)));
        }
        let shape = self.s.graph[n].shape;
        if let (Shape::Proj(_), None) = (shape, form) {
            needs.classes.push(self.s.graph.parts(n)[0]);
        }
        if matches!(shape, Shape::App | Shape::Proj(_)) {
            let on = self.waits_on(n).unwrap_or_default();
            needs
                .stuck
                .extend((form.is_none() || !on.is_empty()).then_some(n));
            needs.classes.extend(on);
        }
    }

    /// What follows from the unions so far: new members of the classes, constructors to put in, and arguments to compare. Whether there is more to do.
    fn follows_up(&mut self, needs: &mut Needs) -> bool {
        needs.beside = false;
        let gained = self.puts_in(&needs.stuck);
        let (forms, classes) = (&self.s.forms, &self.s.classes);
        for n in &needs.stuck {
            let made = forms.went_to.get(n).filter(|_| needs.own.contains(n));
            needs.own.extend(made.copied());
        }
        needs.stuck.retain(|&n| !forms.went_on(n));
        if gained {
            return true;
        }
        let (mut roots, mut work) = (Set::default(), needs.stuck.len() + needs.alike.len());
        needs.classes.retain(|&n| roots.insert(classes.root(n)));
        for n in needs.classes.clone() {
            let size = classes.size(n);
            if needs.sizes.insert(classes.root(n), size) != Some(size) {
                classes.members(n).for_each(|n| needs.meets(n, 0));
                work += size as usize;
            }
        }
        self.tc.spend(1 + (work + roots.len()) as u64 / 16);
        if !needs.queue.is_empty() {
            return true;
        }
        let before = (needs.pairs.len(), self.s.classes.waiting());
        needs.pairs.retain(|&[a, b]| !self.s.classes.same(a, b));
        for pair in needs.pairs.clone() {
            let as_it_is = pair.map(|it| (self.s.classes.root(it), self.s.classes.size(it)));
            if needs.looked_at.insert(as_it_is) {
                self.tc.spend(u64::from(as_it_is[0].1 + as_it_is[1].1) / 8);
                self.pairs_members(needs, pair);
            }
        }
        let count = needs.pairs.len();
        for [x, y] in needs.alike.clone() {
            let both = self.arguments(x).1.into_iter().zip(self.arguments(y).1);
            let apart = both
                .map(<[Id; 2]>::from)
                .find(|&[a, b]| !self.s.classes.same(a, b));
            apart.into_iter().for_each(|it| needs.wants(it));
        }
        count < needs.pairs.len() || before.1 < self.s.classes.waiting()
    }

    /// What two terms share that have like heads and as many arguments; and the head with these.
    fn arguments(&self, mut n: Id) -> ([u32; 3], Vec<Id>) {
        let (graph, mut all) = (&self.s.graph, Vec::new());
        while graph[n].shape == Shape::App {
            all.push(graph.parts(n)[1]);
            n = graph.parts(n)[0];
        }
        let ([form, which], count) = (graph[n].shape.words(graph[n].term), all.len() as u32);
        all.push(n);
        all.reverse();
        match graph[n].shape {
            _ if count == 0 => ([form, which, 0], graph.parts(n).to_vec()),
            Shape::Whole => ([0, self.s.classes.root(n).0, count], all),
            _ => ([form, which, count], all),
        }
    }

    fn pairs_members(&mut self, needs: &mut Needs, pair: [Id; 2]) {
        // (a literal is held against a constructor's application by its outermost constructor)
        for k in 0..2 {
            let (s, other) = (&self.s, pair[1 - k]);
            let literal = s
                .classes
                .built(pair[k])
                .first()
                .filter(|&&it| s.graph.is_literal(it));
            let applied = |it: &Id| matches!(s.graph[*it].shape, Shape::Con(_));
            if let Some(&it) = literal.filter(|_| s.classes.built(other).iter().any(applied)) {
                self.peels(it);
            }
        }
        let compared = |n: &Id| match self.s.graph[*n].shape {
            Shape::Con(_) | Shape::Rec(_) => true,
            Shape::Whole => false,
            _ => needs.stepwise,
        };
        // (of those whose parts are equal, one stands for all)
        let [left, right] = pair.map(|class| {
            let (classes, mut seen) = (&self.s.classes, Set::default());
            let all = classes.members(class).filter(compared);
            let all = all.map(|n| (n, self.arguments(n)));
            let new = |(_, (head, parts)): &(_, (_, Vec<Id>))| {
                seen.insert((
                    *head,
                    Vec::from_iter(parts.iter().map(|&it| classes.root(it))),
                ))
            };
            Vec::from_iter(all.filter(new).map(|(n, it)| (it.0, n)))
        });
        self.tc.spend((left.len() * right.len()) as u64 / 16);
        for (head, x) in left {
            let like = right.iter().filter(|it| it.0 == head).map(|it| [x, it.1]);
            (needs.alike).extend(like.filter(|&it| needs.paired.insert((it, true))));
        }
    }

    /// The projections among the parts of the goal's sides, the outermost last.
    fn projected_in_the_goal(&self) -> Vec<Id> {
        let (mut todo, mut seen, mut all) = (self.goal.sides.to_vec(), Set::default(), Vec::new());
        while let Some(n) = todo.pop() {
            if seen.insert(n) {
                all.extend(matches!(self.s.graph[n].shape, Shape::Proj(_)).then_some(n));
                todo.extend(self.s.graph.parts(n));
            }
        }
        all.reverse();
        all
    }

    /// The sides of the equations that may compute, the first last. `connected`: of those alone that share a variable with the goal, or with such an equation.
    fn other_sides(&mut self, connected: bool) -> Vec<Id> {
        let (graph, terms) = (&self.s.graph, self.tc.m.terms);
        let free = |sides: [Id; 2]| sides.map(|it| terms.all_free(graph[it].term)).concat();
        let plain = self.s.equations.iter();
        let plain = Vec::from_iter(plain.map(|it| (it.sides, free(it.sides))));
        let mut naming = Map::<_, Vec<usize>>::default();
        for (k, (_, own)) in plain.iter().enumerate() {
            (own.iter()).for_each(|&x| naming.entry(x).or_default().push(k));
        }
        let (mut named, mut taken) = (VecDeque::from(free(self.goal.sides)), Set::default());
        let mut order = Vec::new();
        while let Some(x) = named.pop_front() {
            for k in naming.remove(&x).unwrap_or_default() {
                if taken.insert(k) {
                    order.push(k);
                    named.extend(&plain[k].1);
                }
            }
        }
        order.extend((0..plain.len()).filter(|k| !connected && !taken.contains(k)));
        let all = order
            .into_iter()
            .rev()
            .flat_map(|k| plain[k].0.into_iter().rev());
        let all = all.filter(|&n| graph[n].may_compute).collect();
        self.tc.spend(plain.len() as u64);
        all
    }

    /// The normal form of a side, whatever its head.
    fn computes_whole(&mut self, n: Id) -> Option<Id> {
        let it = &self.s.graph[n];
        (it.may_compute && it.normal.is_none()).then_some(())?;
        let head = self.head_form(n)?;
        let form = self.has_the_form(n, head, true)?;
        self.s.graph[n].normal = Some(form);
        Some(form)
    }

    /// The normal forms of these terms on this share, until the sides are joined.
    fn computes_these(&mut self, all: impl IntoIterator<Item = Id>, share: Bound) -> bool {
        for n in all {
            match self.on_share(share, |cc| cc.computes_whole(n)) {
                Some(Some(_)) if self.close() => return true,
                None => break,
                _ => {}
            }
        }
        false
    }

    /// The normal forms of the goal's sides, and of those of the equations that are connected to it.
    pub fn computes_the_near_sides(&mut self) -> bool {
        let near = self.other_sides(true);
        let all = self.goal.sides.into_iter().chain(near.into_iter().rev());
        self.computes_these(all, Bound::NormalForms)
    }

    /// When all else is computed, if a bound was met. Whether the sides are joined.
    pub fn computes_the_sides(&mut self) -> bool {
        if !self.shares.met_any() || self.shares.small && self.shares.ran_out {
            return false;
        }
        let (others, unions) = (self.other_sides(false), self.s.classes.unions);
        let all = self.goal.sides.into_iter().chain(others.into_iter().rev());
        self.computes_these(all, Bound::Sides)
            || unions < self.s.classes.unions && self.computes_all()
    }
}
