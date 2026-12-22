// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the arithmetic hands back to the equations: answers of `compare`, settled cases of operations, equal arguments, numbers
//! with one value, and successors.

use super::numbers::Solved;
use super::plain::no_value;
use super::proof::Of;
use super::says::Says;
use super::search::Goal;
use super::splits::Split;
use super::sums::Lin;
use super::terms::{Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::trail::{Now, Number, Once, Stack, Table, undone};
use super::{Search, Try};
use crate::int::Int;
use crate::omega::kit::K;
use antt_values::{Map, Set, Tag};
use std::rc::Rc;

/// How many layers of constructors are gone through in arguments that may be equal.
const LAYERS: u32 = 4;
const ANY: u32 = u32::MAX;

/// `grind` reads `t + c` as a successor up to this `c`; `grind_qf` does if it has so many steps left for each unit of `c`.
const PEELED: u64 = 8;
const A_STEP: u64 = 400;

/// How many pairs of numbers the values are made to keep apart, and how many parts of a goal count as near it.
const KEPT: usize = 16;
const NEAR: usize = 64;
/// One part in so many of a search's steps may go into keeping more pairs apart.
const FOR_MANY: u64 = 64;
/// A number on which a match waits is split if it is known to be no more than this: in `grind`, and in `grind_qf`.
const FEW: [i128; 2] = [8, 256];
/// The steps in which to see that a type asks for no value at a successor.
const A_LOOK: u64 = 5_000;

undone! {
    pub struct Returns {
        /// terms whose classes have grown, for numbers.rs
        pub joined: Stack<N>,
        pub gone_through: Number,
        seen: Number,
        /// the numbers that stand in calls and values, and the first for each sum
        arguments: Once<N>,
        sums: Table<Rc<Lin>, N>,
        /// when the calls were last gone through in vain: the version of the values, and how many arguments, terms in sight and
        /// joins there were; and the calls that may hold two numbers of one value
        scanned: Now<([u64; 4], Rc<[N]>)>,
        compares: Stack<N>,
        /// the matches on numbers
        matches: Stack<N>,
        answered: Once<N>,
        /// how many operations had their case looked for, and at what depth of cases; those whose case is settled
        looked: Number,
        looked_at: Number,
        pub settled: Once<N>,
        /// those between whose arguments an order has become known, and how many of them have been looked at
        pub ordered: Stack<N>,
        ordered_looked: Number,
        /// orders that the values were made to keep though no fact asks for them
        kept_apart: Now<Vec<(bool, N, N)>>,
        /// numbers that were held against their values, with the depth; each `min` or `max` whose arguments were compared, with `!depth`
        forced: Once<(N, u64)>,
        /// the numbers on which an operation or a match waits, and how far the terms in sight have been gone through for them
        to_force: Once<N>,
        seen_to_force: Number,
        /// sums that were read as successors, and numbers that were asked whether they are above 0
        peeled: Once<N>,
        above: Once<(N, u64)>,
        /// how often the goal has gone on at a successor
        gone_on: Number,
    }
}

/// What a term is at the values.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Is {
    Number(Lin),
    Class(N),
    Made(Head, Vec<u32>),
}

#[derive(Default)]
struct Looks {
    solved: Option<Solved>,
    of: Map<(N, u32), u32>,
    known: Map<Is, u32>,
}

impl Search<'_, '_, '_> {
    /// A `compare a b` whose answer is known gives its order, equal sums are joined, and an operation whose case is settled gives its
    /// equation. Whether anything was added.
    pub fn hand_back(&mut self) -> Try<bool> {
        let mut more = false;
        while let Some(&n) = self.equal.seen.get(self.numbers.back.seen.at()) {
            self.numbers.back.seen.0 += 1;
            if matches!(self.head(n), Head::Op(_)) && self.is_compare(n) {
                self.numbers.back.compares.push(n);
            }
            if matches!(self.head(n), Head::Elim(_)) && self.is_a_number(self.kid(n, 0)) {
                self.numbers.back.matches.push(n);
            }
            if self.summands(n).is_none() {
                more |= self.one_sum(n);
            } else if let sum = self.lin(n)
                && sum.terms.is_empty()
                && self.form(n).is_none()
            {
                let k = self.numeral_term(&sum.c);
                self.see(k);
                more |= self.same_sum(n, k).map(|p| self.join(p)).is_some();
            }
        }
        self.toil(self.numbers.back.compares.len() as u64);
        for k in 0..self.numbers.back.compares.len() {
            let n = self.numbers.back.compares[k];
            if let Some(to) = self.form(n)
                && self.numbers.back.answered.insert(n)
            {
                more = true;
                self.answered(n, to);
            }
        }
        // (where the goal asks for a value, these come before the cases that could choose another)
        let due = self.of_numbers.needed_a_case
            || !(self.by_cases().is_empty() || self.call.takes_any_term(self.tc));
        Ok(more || due && self.settled_cases()?)
    }

    /// Joins arguments that are one sum, however it is arranged.
    fn one_sum(&mut self, call: N) -> bool {
        let mut more = false;
        for x in self.kids(call).to_vec() {
            let code = matches!(self.head(x), Head::Code(..)) && !self.is_seen(x);
            for x in if code { self.kids(x).to_vec() } else { vec![x] } {
                if self.is_a_number(x) {
                    self.numbers.back.arguments.insert(x);
                }
            }
            if self.summands(x).is_some_and(|it| !it.is_empty()) && self.is_seen(x) {
                let sum = self.lin(x);
                match self.numbers.back.sums.get(&sum).copied() {
                    None => self.numbers.back.sums.insert(sum, x),
                    Some(first) if self.same(first, x) => {}
                    Some(first) => {
                        let p = self.same_sum(first, x).expect("one sum");
                        self.join(p);
                        more = true;
                    }
                }
            }
        }
        more
    }

    fn answered(&mut self, n: N, to: N) {
        let Head::Con(c) = self.head(to) else { return };
        let by = [K::CompareLt, K::CompareEq, K::CompareGt][self.tc.m.con_ref(c).at as usize];
        let (a, b) = (self.kid(n, 0), self.kid(n, 1));
        let args = [self.term(a), self.term(b), self.explain(n, to)];
        if by == K::CompareEq {
            let p = self.by(by, &args, Of::Path(a, b));
            return self.join(p);
        }
        let (a, b) = if by == K::CompareLt { (a, b) } else { (b, a) };
        let (p, above) = (self.by(by, &args, Of::Untold), self.suc(a));
        self.know_an_order(above, b, p);
    }

    fn settled_cases(&mut self) -> Try<bool> {
        if self.numbers.back.looked_at.0 != self.way.depth.0 {
            (self.numbers.back.looked.0, self.numbers.back.looked_at) = (0, self.way.depth);
        }
        loop {
            let it = &self.numbers.back;
            let t = if let Some(&t) = it.ordered.get(it.ordered_looked.at()) {
                self.numbers.back.ordered_looked.0 += 1;
                t
            } else if let Some(&t) = self.by_cases().get(it.looked.at()) {
                self.numbers.back.looked.0 += 1;
                t
            } else {
                return Ok(false);
            };
            self.toil(1);
            let op = self.operation(t);
            if op == Some(K::Div) || !self.is_seen(t) || self.numbers.back.settled.contains(&t) {
                continue;
            }
            let (a, b) = (self.kid(t, 0), self.kid(t, 1));
            let (by, low, high) = match self.follows_le_flat(b, a)? {
                Some(by) => (by, b, a),
                None => match self.follows_le_flat(a, b)? {
                    Some(by) => (by, a, b),
                    None => continue,
                },
            };
            let (x, y) = match op {
                Some(K::Sub) if low == a => (t, self.numeral_term(&Int::ZERO)),
                Some(K::Sub) => (self.operate(K::Add, &[t, b]), a),
                Some(K::Min) => (t, low),
                _ => (t, high),
            };
            let case = usize::from((low == a) == (op == Some(K::Sub)));
            let p = self.by_a_law(t, 2 + case, Some(by), Of::Path(x, y));
            self.know_an_order(low, high, by);
            self.numbers.back.settled.insert(t);
            self.see_and_join(p);
            return Ok(true);
        }
    }

    /// A number that terms share if they are alike at the values, through so many layers of constructors.
    fn look(&mut self, n: N, layers: u32, all: &mut Looks) -> u32 {
        self.probe();
        kept!(all.of, (n, layers), {
            self.toil(1);
            // (working it out may come back to the same term)
            let (next, whole) = (all.known.len() as u32, Is::Class(self.root(n)));
            (all.of).insert((n, layers), *all.known.entry(whole).or_insert(next));
            let is = match self.inside(n, layers) {
                _ if self.is_a_number(n) => Is::Number(match &all.solved {
                    Some(it) => self.in_solved_form(n, it),
                    None => Lin::of(self.value(n)),
                }),
                Some((it, layers)) => self.by_parts(it, layers, all),
                None => Is::Class(self.root(n)),
            };
            let next = all.known.len() as u32;
            *all.known.entry(is).or_insert(next)
        })
    }

    fn by_parts(&mut self, n: N, layers: u32, all: &mut Looks) -> Is {
        let parts = self.kids(n).to_vec().into_iter();
        Is::Made(
            self.head(n),
            parts.map(|it| self.look(it, layers, all)).collect(),
        )
    }

    /// The term by whose parts this part of a call is compared, and the layers that are left there.
    fn inside(&mut self, n: N, layers: u32) -> Option<(N, u32)> {
        let less = match layers == ANY {
            true => Some(ANY),
            false => layers.checked_sub(1),
        };
        match self.head(n) {
            Head::Code(..) => return Some((n, less?)),
            Head::App if self.type_head(n).tag() == Tag::Pi => return Some((n, layers)),
            _ => {}
        }
        let form = self.form(n)?;
        let made = matches!(self.head(form), Head::Con(_) | Head::Rec(_));
        made.then_some((form, less?))
    }

    /// The leftmost two numbers at like places that are not the same.
    fn first_to_differ(&mut self, a: N, b: N, layers: u32) -> Option<(N, N)> {
        self.probe();
        self.toil(1);
        (0..self.kids(a).len()).find_map(|k| {
            let (x, y) = (self.kid(a, k), self.kid(b, k));
            if self.same(x, y) {
                None
            } else if self.is_a_number(x) {
                Some((x, y))
            } else {
                let ((x, layers), (y, _)) = (self.inside(x, layers)?, self.inside(y, layers)?);
                self.first_to_differ(x, y, layers)
            }
        })
    }

    /// For calls whose arguments the values make equal: an equation is proved and joined (`Ok`), or asked for as a split.
    /// Two numbers that need not be equal are first given other values, so that a split is made only where that fails.
    pub fn arguments_to_equate(&mut self) -> Try<Option<Result<(), Split>>> {
        let (mut kept, mut left) = (self.numbers.back.kept_apart.get().clone(), None);
        let mut todo = self.equal_arguments(None);
        // (if all are told apart the values have changed, and what waits on them is looked at again)
        let changed = (!todo.is_empty()).then_some(Ok(()));
        if !todo.is_empty() && self.by_the_equations()? {
            return Ok(changed);
        } else if !todo.is_empty() && !kept.is_empty() && !self.may_keep(&kept)? {
            kept.clear();
        }
        while left.is_none() && !todo.is_empty() {
            for (a, b) in todo {
                self.has_steps()?;
                if self.value(a) != self.value(b) {
                    continue;
                }
                let (began, keeps) = (
                    self.steps(),
                    kept.len() < KEPT || self.of_numbers.for_many < self.how.steps / FOR_MANY,
                );
                let told = match keeps {
                    true => self.told_apart(a, b, &mut kept)?,
                    false => Some(self.follows_eq(a, b)?),
                };
                self.of_numbers.for_many += u64::from(kept.len() > KEPT) * (self.steps() - began);
                match told {
                    Some(Some(p)) => {
                        self.join(p);
                        return Ok(Some(Ok(())));
                    }
                    Some(None) => left = left.or(Some(Err(Split::Equal(a, b)))),
                    None => self.numbers.back.kept_apart.set(kept.clone()),
                }
                if left.is_some() && !keeps {
                    break;
                }
            }
            todo = self.equal_arguments(None);
        }
        (left.or(changed)).map_or_else(|| self.factors_to_equate(true), |it| Ok(Some(it)))
    }

    /// Before an equation of numbers is taken as two orders: equal arguments, factors and forced numbers that need no split.
    pub fn equate_outright(&mut self, goal: Goal) -> Try<bool> {
        let Says::Eq(a, b) = self.says(goal.is) else {
            return Ok(false);
        };
        if !self.is_a_number(a) {
            return Ok(false);
        }
        let todo = self.equal_arguments(None);
        if !todo.is_empty() && self.by_the_equations()? {
            return Ok(true);
        }
        let (mut near, mut at) = (vec![a, b], 0);
        while let Some(&n) = near.get(at).filter(|_| near.len() < NEAR) {
            near.extend(self.kids(n));
            at += 1;
        }
        for (a, b) in (todo.into_iter()).filter(|it| near.contains(&it.0) || near.contains(&it.1)) {
            if self.join_if(a, b)? {
                return Ok(true);
            }
        }
        Ok(self.factors_to_equate(false)?.is_some() || self.forced_numbers()?)
    }

    /// Joins arguments that the equations alone make equal.
    fn by_the_equations(&mut self) -> Try<bool> {
        let solved = self.equations_solved();
        let mut more = false;
        for (a, b) in self.equal_arguments(Some(solved)) {
            more |= self.join_if(a, b)?;
        }
        Ok(more)
    }

    /// For each two calls whose arguments the values make equal, and whose results they do not: the first such numbers that are not
    /// the same. With `solved`: for each two calls whose arguments are equal by the equations.
    fn equal_arguments(&mut self, solved: Option<Solved>) -> Vec<(N, N)> {
        let layers = if self.ground { ANY } else { LAYERS };
        let (by_values, mut pairs) = (solved.is_none(), Vec::new());
        let mut looks = Looks {
            solved,
            ..Looks::default()
        };
        self.catch_up();
        let numbers = [
            self.version(),
            self.numbers.back.arguments.all().len() as u64,
        ];
        let (then, had) = self.numbers.back.scanned.get().clone();
        let again = by_values && then[..2] == numbers && numbers[1] > 0;
        // (only what holds a number that looks like one of another class is gone through)
        let (mut first, mut todo) = (Map::default(), Vec::new());
        for x in self
            .numbers
            .back
            .arguments
            .all()
            .to_vec()
            .into_iter()
            .filter(|_| !again)
        {
            let other = *first.entry(self.look(x, 0, &mut looks)).or_insert(x);
            todo.extend([other, x].into_iter().filter(|_| !self.same(other, x)));
        }
        // (with the numbers as they were when nothing was found, only the functions of new calls and of joined parts are looked at)
        let new = &self.equal.seen[if again {
            then[2] as usize
        } else {
            self.equal.seen.len()
        }..];
        let joined = &self.equal.joined[if again {
            then[3] as usize
        } else {
            self.equal.joined.len()
        }..];
        todo.extend(joined.iter().map(|it| it.1));
        let (mut all, mut met) = (new.to_vec(), Set::default());
        while let Some(n) = todo.pop() {
            if met.insert(self.root(n)) {
                for m in self.class(n) {
                    let users =
                        Vec::from_iter(self.users_of(m).filter(|&it| {
                            self.is_seen(it) || matches!(self.head(it), Head::Code(..))
                        }));
                    self.toil(1 + users.len() as u64);
                    for it in users {
                        let made = matches!(self.head(it), Head::Con(_) | Head::Rec(_));
                        if made || self.inside(it, 1).is_some_and(|whole| whole.0 == it) {
                            todo.push(it);
                        }
                        all.push(it);
                    }
                }
            }
        }
        let function = |s: &Self, n| (s.head(n), s.root(s.spine(n).0));
        let calls = |&n: &N| {
            !matches!(
                self.head(n),
                Head::Var(..) | Head::Con(_) | Head::Num(_) | Head::Proj(_)
            )
        };
        all.retain(calls);
        let moved = Set::from_iter(all.iter().filter(|_| again).map(|&n| function(self, n)));
        if again && all.is_empty() {
            return pairs;
        }
        all.extend(had.iter().filter(|_| again));
        all.sort_unstable();
        all.dedup();
        let all = Rc::<[N]>::from(all);
        let mut calls = Map::<Is, N>::default();
        for &n in all.iter() {
            let call = match self.head(n) {
                _ if again && !moved.contains(&function(self, n)) => false,
                Head::App => true,
                Head::Op(_) => {
                    self.summands(n).is_none()
                        && !matches!(self.operation(n), Some(K::Sub | K::Min | K::Max | K::Mul))
                }
                Head::Data(d, ..) => d != self.kit.le.0 && !self.kids(n).is_empty(),
                Head::Elim(_) | Head::Record(..) => !self.kids(n).is_empty(),
                _ => false,
            };
            if !call {
                continue;
            }
            let is = self.by_parts(n, layers, &mut looks);
            let first = *calls.entry(is).or_insert(n);
            if self.alike(first, n)
                || by_values && self.is_a_number(n) && self.value(n) == self.value(first)
            {
                continue;
            }
            pairs.extend(self.first_to_differ(first, n, layers));
        }
        if by_values && pairs.is_empty() {
            let now = [self.equal.seen.len(), self.equal.joined.len()].map(|it| it as u64);
            (self.numbers.back.scanned).set(([numbers[0], numbers[1], now[0], now[1]], all));
        }
        pairs
    }

    /// Equates the numbers on which an operation or a match waits with their value, if it is the only one possible; and the arguments
    /// of a `min` or `max`, if their equation follows.
    pub fn forced_numbers(&mut self) -> Try<bool> {
        let (mut more, depth) = (false, self.way.depth.0);
        while let Some(&n) = self.equal.seen.get(self.numbers.back.seen_to_force.at()) {
            self.numbers.back.seen_to_force.0 += 1;
            let waits = match self.head(n) {
                _ if matches!(self.operation(n), Some(K::Sub | K::Min | K::Max)) => 0,
                Head::Op(_) if self.summands(n).is_none() => 2,
                Head::Elim(_) => 1,
                _ => 0,
            };
            for x in Vec::from_iter(self.kids(n).iter().take(waits).copied()) {
                if self.numeral(x).is_none() && self.is_a_number(x) {
                    self.numbers.back.to_force.insert(x);
                    // (and the one unknown of a sum)
                    if let [(unknown, _)] = self.lin(x).terms[..] {
                        self.numbers.back.to_force.insert(unknown);
                    }
                }
            }
        }
        for x in self.numbers.back.to_force.all().to_vec() {
            let known = self.form(x).is_some_and(|it| self.numeral(it).is_some());
            if known || self.numbers.back.forced.contains(&(x, depth)) {
                continue;
            }
            let by_cases = (self.operation(x)).is_some_and(|it| it != K::Mul && it != K::Pow);
            let Some(k) = (self.told_value(x)).or_else(|| by_cases.then(|| self.value(x))) else {
                continue;
            };
            self.numbers.back.forced.insert((x, depth));
            let k = self.numeral_term(&k);
            more |= self.join_if(x, k)?;
        }
        // (both cases of a `min` or `max` hold where its arguments are equal)
        self.toil(self.by_cases().len() as u64);
        for t in self.by_cases().to_vec() {
            let (a, b) = (self.kid(t, 0), self.kid(t, 1));
            if matches!(self.operation(t), Some(K::Min | K::Max))
                && !self.same(a, b)
                && self.value(a) == self.value(b)
                && self.numbers.back.forced.insert((t, !depth))
            {
                more |= self.join_if(a, b)?;
            }
        }
        Ok(more)
    }

    /// The matches in sight that wait on a number, each with that number.
    fn waited_for(&mut self) -> Vec<(N, N)> {
        let all = (self.numbers.back.matches.iter()).map(|&n| (n, self.kid(n, 0)));
        let all = Vec::from_iter(all.filter(|it| self.form(it.1).is_none()));
        self.toil(self.numbers.back.matches.len() as u64);
        all
    }

    /// `suc (x - 1)`.
    fn as_a_successor(&mut self, x: N) -> N {
        let one = self.numeral_term(&Int::ONE);
        let less = self.operate(K::Sub, &[x, one]);
        self.suc(less)
    }

    /// The goal is a type that waits on a number above 0: it goes on at the successor that this is, up to `PEELED` times. Not if it
    /// then asks for a value, which would not compute once it is carried back along the equation.
    pub fn the_goal_goes_on(&mut self, goal: Goal) -> Try<bool> {
        if self.says(goal.is) != Says::Opaque || self.numbers.back.gone_on.0 >= PEELED {
            return Ok(false);
        }
        let ty = self.type_term(goal.is);
        let (n, args) = self.spine(ty);
        let on = matches!(self.head(n), Head::Elim(_)).then(|| self.kid(n, 0));
        let plain = |x| self.node(x).of_the_text || matches!(self.head(x), Head::Var(..));
        let on = on.filter(|&x| plain(x) && self.form(x).is_none());
        let Some(x) = on.filter(|&x| self.is_a_number(x) && self.value(x).is_pos()) else {
            return Ok(false);
        };
        if !args.is_empty() && self.is_leaned_on(n, 0) {
            // (the arguments have other types at the successor)
            return Ok(false);
        }
        let (to, args) = (
            self.as_a_successor(x),
            Vec::from_iter(args.iter().map(|&it| self.shown(it))),
        );
        let (frame, at, cx, kit) = (self.node(n).val, self.shown(to), self.cx, &self.kit);
        let any = self.tc.a_look(A_LOOK, |tc| {
            let it = tc.m.replay(frame, at);
            let it = tc.m.apps(it, args.iter().copied());
            no_value(tc, kit, cx, it)
        });
        let on = any.or_broken(&self.broken) == Some(true) && self.join_if(x, to)?;
        self.numbers.back.gone_on.0 += u64::from(on);
        Ok(on)
    }

    /// A match that waits on `t + c` or `c + t` goes on at the successor that it is.
    pub fn sums_as_successors(&mut self) -> Try<bool> {
        let mut more = false;
        for (_, x) in self.waited_for() {
            for n in self.class(x) {
                let at = (0..2).find(|&k| {
                    self.operation(n) == Some(K::Add) && self.numeral(self.kid(n, k)).is_some()
                });
                let Some(at) = at else { continue };
                let c = self.numeral(self.kid(n, at)).expect("a numeral") - &Int::ONE;
                let most = match self.ground {
                    true => self.tc.room() / A_STEP,
                    false => PEELED,
                };
                if c.is_neg()
                    || c >= Int::from(i128::from(most))
                    || !self.numbers.back.peeled.insert(n)
                {
                    continue;
                }
                let mut both = [self.kid(n, 0), self.kid(n, 1)];
                both[at] = self.numeral_term(&c);
                let less = match c.is_zero() {
                    true => both[1 - at],
                    false => self.operate(K::Add, &both),
                };
                let to = self.suc(less);
                more |= self.join_if(n, to)?;
                break;
            }
        }
        Ok(more)
    }

    fn join_if(&mut self, a: N, b: N) -> Try<bool> {
        let found = self.follows_eq(a, b)?;
        Ok(found.map(|p| self.see_and_join(p)).is_some())
    }

    /// A match that waits on a small number asks for a split. One of the text that waits on `n` goes on at `suc (n - 1)` if `n` is above
    /// 0 (`Ok`); else `grind` asks for that as a split.
    pub fn above_zero(&mut self) -> Try<Option<Result<(), Split>>> {
        let [zero, one] = [Int::ZERO, Int::ONE].map(|k| self.numeral_term(&k));
        let (depth, mut open) = (self.way.depth.0, None);
        let few = self.numeral_term(&Int::from(FEW[usize::from(self.ground)]));
        for (n, x) in self.waited_for() {
            // (a bounded number has only so many predecessors, whatever brought it)
            if self.ground
                && !self.recurs(n)
                && self.may_be_split(x)
                && self.follows_le_flat(x, few)?.is_some()
            {
                return Ok(Some(Err(Split::Term(x))));
            }
            // (and only so many values, each of which lets the match compute)
            if !self.ground && self.follows_le_flat(x, few)?.is_some() {
                let value = self.value(x);
                return Ok(Some(Err(Split::Equal(x, self.numeral_term(&value)))));
            }
            if !self.node(n).of_the_text || !self.numbers.back.above.insert((x, depth)) {
                continue;
            }
            if self.follows_le(one, x)?.is_some() {
                let to = self.as_a_successor(x);
                if self.join_if(x, to)? {
                    return Ok(Some(Ok(())));
                }
            } else if !self.ground && !self.numbers.back.peeled.contains(&x) {
                open = open.or(Some(x));
            }
        }
        Ok(open.map(|x| {
            self.numbers.back.peeled.insert(x);
            Err(Split::Order(x, zero))
        }))
    }
}
