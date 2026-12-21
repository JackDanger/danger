// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The splits that a case may make, and which comes first.

use super::cases::{Gives, Step};
use super::learn::{Known, Taught};
use super::near::FAR;
use super::proof::P;
use super::says::{Says, St};
use super::search::{Goal, UNROLLS};
use super::terms::{self, Head, N};
use super::told::Count;
use super::trail::{Now, Number, Once, Stack, Table, kept, undone};
use super::{Search, Stop, Try};
use antt_values::cube::INDICES;
use antt_values::value::OPEN;
use antt_values::{Kind, Map, Node, Set, Sort, Tm, View};
use std::rc::Rc;

/// The most terms of recursive types that are split on the way to a case.
const UNROLLED: u64 = 24;
/// The steps of an early inversion, and of all that fail.
const A_GLANCE: u64 = 3_000;
const GLANCES: u64 = 20_000;

undone! {
    pub struct Splits {
        /// the sums at hand below this place need no split, nor do those in `sums_done`
        sums: Number,
        pub sums_done: Once<usize>,
        /// how many of the terms in sight have been gone through
        seen: Number,
        /// the matches among them that wait (`waiting`)
        matches: Now<Rc<[(N, N)]>>,
        /// for a field that a split has bound: the term that was split
        pub field_of: Table<N, N>,
        /// the terms that have been split on
        split: Once<N>,
        /// matches that have told all that they can, and those that `invert_matches` has gone through
        pub settled: Once<N>,
        pub asked: Once<N>,
        /// terms of which one constructor is left
        pub forced: Stack<N>,
        /// splits whose cases have been gone through for common bounds, and proofs in families that have been split
        pub bounded: Once<Split>,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Split {
    /// a sum at hand
    Sum(St, P),
    /// a term of a data type, by its constructors
    Term(N),
    /// a proof in a family, each case of which knows how the indices match the constructor's
    Family(St, P),
    /// `a ≤ b`, or `b < a`
    Order(N, N),
    /// `a ≡ b`, or `a ≢ b`, of numbers
    Equal(N, N),
}

pub enum Next {
    /// something was added with no split
    More,
    Proved(P),
    /// the split, and whether it branches
    Split(Split, bool),
    Nothing,
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// the most records that a part of a goal has opened, for the parts after it
    pub opened: usize,
    small: Map<St, bool>,
    recurs: Map<N, bool>,
    kinds: Map<N, [bool; 2]>,
    pub branches: Map<N, Rc<[super::forced::Branch]>>,
    /// splits in whose cases no order was found, and the steps that the look for bounds has taken in vain
    pub unbounded: Set<Split>,
    pub in_vain: u64,
    pub denials: [Option<(Tm, usize)>; 3],
    /// for each split whose cases were all closed with what they gave: when that was last; and the last such split, with the number
    /// of cases around it
    served: Map<Split, u32>,
    last: Option<(Split, usize)>,
    /// how often the splits have been begun anew, which tells their order
    pub round: u32,
    /// what early inversions have taken in vain
    glanced: u64,
}

impl Search<'_, '_, '_> {
    /// `asked`: the split for which the goal asks.
    pub fn choose_a_split(&mut self, goal: Goal, asked: Option<Split>) -> Try<Next> {
        let learns = self.learns(goal);
        let (sums, forced) = match self.with_no_branch(goal, learns) {
            Ok(left) => left,
            Err(next) => return Ok(next),
        };
        let (premise, awaited) = (self.a_premise_asks(), self.awaited());
        let [asked, premise] = [asked, premise].map(|it| self.unless_made(it, goal));
        if self.bound_all_cases(goal, &sums, &awaited)? {
            return Ok(Next::More);
        } else if !self.witnesses.by_name.0
            && let Some(it) = self.stands_before_the_goal(goal)?
            && self.way.path.iter().all(|step| step.of != it)
        {
            return Ok(Next::Split(it, true));
        }
        let term = |n| Next::Split(Split::Term(n), !forced.contains(&n));
        if let Some(Split::Term(n)) = asked
            && !(self.how.means.holds_back || self.witnesses.by_name.0)
            && let Some(it) = self.would_tell(n)
            && self.way.path.iter().all(|step| step.of != it)
        {
            return Ok(Next::Split(it, true));
        }
        if let Some(Split::Term(n)) = premise
            && learns
            && sums.is_empty()
            && self.has_two_constants(n)
        {
            return Ok(term(n));
        }
        if learns && sums.len() + awaited.len() + usize::from(asked.is_some()) > 1 {
            // (a field deep in a side of the goal waits for the matches that may tell it)
            let inside = matches!((asked, self.says(goal.is)), (Some(Split::Term(n)), Says::Eq(a, b))
                if !(self.same(n, a) || self.same(n, b)));
            let own = if inside { FAR - 1 } else { 0 };
            let mut best = asked.map(|it| ((u32::MAX, own, 0, 0), Ok(it)));
            let mut offer = |rank, it| best = best.filter(|had| had.0 <= rank).or(Some((rank, it)));
            for &k in &sums {
                let (says, by) = self.facts.sums[k];
                let (served, terms) = (self.served(Split::Sum(says, by)), self.sides_named(says));
                // (a sum in a side of the sum that was split last is the rest of that split)
                let rest = (self.way.path.last()).is_some_and(|it| {
                    matches!(it.of, Split::Sum(..)) && self.proofs.names(by, it.place)
                });
                let far = if rest { 0 } else { self.distance(goal, &terms) };
                let idle = far == FAR && !terms.is_empty();
                offer((if idle { served } else { 0 }, far, 0, served), Err(k));
            }
            if let Some(it @ (Split::Order(a, b) | Split::Equal(a, b))) = premise {
                offer((u32::MAX, self.distance(goal, &[a, b]), 1, 0), Ok(it));
            }
            let on = premise.and_then(|it| {
                if let Split::Term(n) = it {
                    Some(n)
                } else {
                    None
                }
            });
            for n in on.into_iter().chain(awaited.iter().copied()) {
                let last = 2 + u32::from(self.is_compare(n));
                let rank = (
                    self.served(Split::Term(n)),
                    self.distance(goal, &[n]),
                    last,
                    self.node(n).height,
                );
                offer(rank, Ok(Split::Term(n)));
            }
            match best.filter(|it| it.0.1 != FAR || it.0.0 != u32::MAX) {
                Some((_, Err(k))) => return Ok(self.a_sum(k, true)),
                Some((_, Ok(Split::Term(n)))) => {
                    // (equal arguments near the goal go ahead in every other round)
                    let waits = self.of_splits.round.is_multiple_of(2) || self.witnesses.by_name.0;
                    let first = match waits || asked == Some(Split::Term(n)) {
                        true => None,
                        false => self.arguments_to_equate()?,
                    };
                    return Ok(match first {
                        Some(Ok(())) => Next::More,
                        Some(Err(it @ Split::Equal(a, b)))
                            if self.distance(goal, &[a, b]) != FAR =>
                        {
                            Next::Split(it, true)
                        }
                        _ => term(self.further_in(n)),
                    });
                }
                Some((_, Ok(it))) => return Ok(Next::Split(it, true)),
                _ => {}
            }
        }
        if let Some(&k) = sums.first() {
            return Ok(self.a_sum(k, true));
        }
        // (the sides of a sum turn on it, and its cases bring no term)
        if let Some(Split::Term(n)) = asked
            && self.says(goal.is) == Says::Sum
            && self.has_two_constants(n)
        {
            return Ok(term(n));
        }
        let asked = asked.or(premise);
        let lowest = self.lowest(awaited, asked.is_some());
        if self.witnesses.by_name.0 {
            let on_data = asked.filter(|it| matches!(it, Split::Term(_)));
            let near = |it: &Split| match *it {
                Split::Order(a, b) | Split::Equal(a, b) => self.distance(goal, &[a, b]) != FAR,
                _ => false,
            };
            let it = (on_data.or(premise.filter(near))).or(lowest.map(Split::Term));
            return Ok(it.map_or(Next::Nothing, |it| Next::Split(it, true)));
        }
        if let Some(it) = asked {
            let lower = lowest.filter(|&n| self.node(n).height < self.height_of(it));
            let lower = lower.filter(|&n| !self.is_compare(n));
            return Ok(lower.map_or(Next::Split(it, true), term));
        }
        if let Some(it) = self.a_denial_asks() {
            return Ok(Next::Split(it, true));
        }
        Ok(match (self.arguments_to_equate()?, lowest) {
            (Some(Ok(())), _) => Next::More,
            (Some(Err(_)), Some(n)) if learns && self.has_two_constants(n) => term(n),
            (Some(Err(it)), _) => Next::Split(it, true),
            (None, Some(n)) => term(n),
            (None, None) => (self.a_join_asks()).map_or(Next::Nothing, |it| Next::Split(it, true)),
        })
    }

    /// The cases of `compare`, by which numbers are split above `Type 0`, state neither the order nor the denial that was asked for, so
    /// such a split is made once on the way to a case.
    pub fn unless_made(&mut self, it: Option<Split>, goal: Goal) -> Option<Split> {
        it.filter(|&it| {
            !matches!(it, Split::Order(..) | Split::Equal(..))
                || self.is_small(goal.is)
                || self.way.path.iter().all(|step| step.of != it)
        })
    }

    /// `Err`: what needs no branch. Else the sums that need a split, and the terms of which one constructor is left.
    pub fn with_no_branch(
        &mut self,
        goal: Goal,
        learns: bool,
    ) -> Result<(Vec<usize>, Vec<N>), Next> {
        let shut = match self.taught(goal) {
            Taught::Proof(p) => return Err(Next::Proved(p)),
            Taught::Shut(all) => all,
        };
        let forced = self.splits.forced.iter().copied();
        let forced = Vec::from_iter(forced.filter(|&n| self.form(n).is_none()));
        let flat = (forced.iter()).find(|&&n| self.is_flat(n) && self.further_in(n) == n);
        let flat = flat.map(|&n| Split::Term(n));
        if let Some(it) = flat.or_else(|| self.all_but_settled(&shut, goal).filter(|_| learns)) {
            return Err(Next::Split(it, false));
        }
        let sums = self.sums_to_split(&shut, learns);
        Ok((sums.map_err(|k| self.a_sum(k, false))?, forced))
    }

    /// The sums at hand that may need a split, by their places.
    pub fn open_sums(&mut self) -> Vec<usize> {
        while self.splits.sums_done.contains(&self.splits.sums.at()) {
            self.splits.sums.0 += 1;
        }
        let all = self.splits.sums.at()..self.facts.sums.len();
        self.toil(all.len() as u64);
        all.filter(|k| !self.splits.sums_done.contains(k)).collect()
    }

    /// Those of which no side is known. `Err`: one with a single side left, which goes ahead of others if the order is `free`.
    fn sums_to_split(&mut self, shut: &[Step], free: bool) -> Result<Vec<usize>, usize> {
        let mut all = Vec::new();
        for k in self.open_sums() {
            let (says, by) = self.facts.sums[k];
            let (mut left, mut holds) = (0, false);
            self.toil(shut.len() as u64 / 8);
            for (j, side) in self.sides(says).iter().enumerate() {
                let known = side.clone().map(|it| self.is_known(&Gives::Says(it)));
                let is_shut = shut.iter().any(|it| match &it.gives {
                    Gives::Says(all) => Some(all) == side.as_ref(),
                    _ => (it.of, it.k) == (Split::Sum(says, by), j),
                });
                holds |= known == Some(Known::Yes);
                left += usize::from(known != Some(Known::No) && !is_shut);
            }
            if holds && !self.is_a_term_in_sight(says, by) {
                self.splits.sums_done.insert(k);
            } else if left <= 1 && (free || all.is_empty()) {
                return Err(k);
            } else {
                all.push(k);
            }
            if !free && !all.is_empty() {
                break;
            }
        }
        Ok(all)
    }

    fn a_sum(&mut self, k: usize, branches: bool) -> Next {
        let (says, by) = self.facts.sums[k];
        self.splits.sums_done.insert(k);
        Next::Split(Split::Sum(says, by), branches)
    }

    /// The term on which `n` waits, and so on down: by the round, while that has no more cases or is the first enumeration, not at all, or
    /// all the way. A test is split ahead of its `compare`.
    pub fn further_in(&mut self, mut n: N) -> N {
        let cases = |s: &mut Self, n| {
            let ty = s.type_head(n);
            s.data_of(ty).map_or((usize::MAX, false), |(data, _)| {
                (
                    data.cons.len(),
                    data.cons.iter().all(|c| c.fields.is_empty()),
                )
            })
        };
        for _ in 0..self.node(n).height.max(64) {
            let on = self.awaited_by(n);
            let stays = match self.of_splits.round % 3 {
                0 => {
                    // (an enumeration's cases bring no new term)
                    let (inner, outer) = (cases(self, on), cases(self, n));
                    inner.0 > outer.0 && (outer.1 || !inner.1)
                }
                way => way == 1,
            };
            if on == n || self.is_compare(on) || stays {
                break;
            }
            n = on;
        }
        n
    }

    /// The term on which a term of this class waits; else `n` itself.
    pub fn awaited_by(&mut self, n: N) -> N {
        let (mut todo, mut left) = (vec![n], 64);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            for m in self.class(it) {
                match self.head(m) {
                    Head::App | Head::Proj(_) => todo.push(self.kid(m, 0)),
                    Head::Elim(_) if let Some(on) = self.waits_for(m) => {
                        return on;
                    }
                    _ => {}
                }
            }
        }
        n
    }

    fn is_a_term_in_sight(&mut self, says: St, by: P) -> bool {
        let super::proof::Pf::Val(v, _) = self.proofs.row(by).is else {
            return false;
        };
        let n = self.read(v, self.ty(says));
        self.is_seen(n) && self.form(n).is_none()
    }

    fn height_of(&self, it: Split) -> u32 {
        match it {
            Split::Sum(..) | Split::Family(..) => 0,
            Split::Term(n) => self.node(n).height,
            Split::Order(a, b) | Split::Equal(a, b) => self.node(a).height.max(self.node(b).height),
        }
    }

    pub fn note_served(&mut self, it: Split) {
        (self.of_splits.served).insert(it, self.used.splits as u32 + 1);
        self.of_splits.last = Some((it, self.way.path.len()));
    }

    /// A rank that is the lower the later the split has served.
    fn served(&self, it: Split) -> u32 {
        u32::MAX - self.of_splits.served.get(&it).copied().unwrap_or(0)
    }

    /// The split that has last served right here, if it can be made again.
    pub fn the_last_that_served(&mut self) -> Option<Split> {
        let (it, _) = (self.of_splits.last.take()).filter(|it| it.1 == self.way.path.len())?;
        let may = match it {
            Split::Term(n) => self.is_seen(n) && self.form(n).is_none() && self.may_be_split(n),
            Split::Sum(says, by) => {
                let mut open = self.open_sums().into_iter();
                let k = open.find(|&k| self.facts.sums[k] == (says, by))?;
                self.splits.sums_done.insert(k)
            }
            _ => false,
        };
        (may && !self.is_too_deep()).then_some(it)
    }

    pub fn note_split(&mut self, n: N) {
        self.splits.split.insert(n);
        self.way.unrolled.0 += u64::from(self.is_recursive(n));
    }

    /// The matches in sight that wait: the term with all its arguments, and the bare match.
    pub fn waiting(&mut self) -> Rc<[(N, N)]> {
        let (had, from) = (self.splits.matches.get().clone(), self.splits.seen.at());
        self.splits.seen.0 = self.equal.seen.len() as u64;
        let new = self.equal.seen[from..].iter().filter_map(|&n| {
            let mut head = n;
            while self.head(head) == Head::App {
                head = self.kid(head, 0);
            }
            matches!(self.head(head), Head::Elim(_)).then_some((n, head))
        });
        let all = had.iter().copied().chain(new);
        let all = Rc::from_iter(all.filter(|it| self.form(self.kid(it.1, 0)).is_none()));
        if all != had {
            self.splits.matches.set(all.clone());
        }
        all
    }

    /// The terms on which a match waits and that may be split for it.
    pub fn awaited(&mut self) -> Vec<N> {
        let mut all = Vec::new();
        for &(whole, n) in self.waiting().iter() {
            let on = self.kid(n, 0);
            if whole == n
                && !self.splits.settled.contains(&n)
                && (self.unrolls(n) || !self.would_unroll(n))
                && self.may_be_split(on)
            {
                all.push(on);
            }
        }
        all
    }

    /// In the stage `UNROLLS` a recursion is unrolled once at the text's terms, and further if it is known to come to a numeral.
    fn unrolls(&mut self, n: N) -> bool {
        let (on, counted) = (self.kid(n, 0), |it| self.numeral(it).is_some());
        self.way.stage.0 == UNROLLS
            && !self.ground
            && (self.node(on).of_the_text || self.form(n).is_some_and(counted))
            && !self.is_a_number(on)
    }

    pub fn may_unroll(&mut self, goal: Goal) -> bool {
        let asks = |s: &mut Self| matches!(s.says(goal.is), Says::Eq(a, b) if s.side_to_split(a, b).is_some());
        !self.awaited().is_empty() || asks(self) || self.a_denial_asks().is_some()
    }

    /// The least tall, the first among equals; `compare a b` after all others.
    /// An older term, or a split that is `asked`, waits behind at most two terms that instances and splits have brought.
    fn lowest(&mut self, mut all: Vec<N>, asked: bool) -> Option<N> {
        let rank = |s: &mut Self, n| (s.is_compare(n), s.node(n).height);
        let lowest = all.iter().copied().min_by_key(|&n| rank(self, n))?;
        let old = |s: &Self, n| s.node(n).chain < s.node(lowest).chain;
        if !asked && !all.iter().any(|&n| old(self, n)) || self.node(lowest).chain == 0 {
            return Some(lowest);
        } else if self.way.passed.0 < 2 {
            self.way.passed.0 += 1;
            return Some(lowest);
        }
        self.way.passed.0 = 0;
        all.retain(|&n| old(self, n));
        all.into_iter().min_by_key(|&n| rank(self, n))
    }

    /// An inversion whose cases are all closed short of a split need not wait for its stage.
    pub fn inverted_at_once(&mut self, goal: Goal) -> Option<P> {
        let began = self.steps();
        (self.of_splits.glanced <= GLANCES && self.learns(goal)).then_some(())?;
        let close = &mut |s: &mut Self| s.short_of_a_split(goal)?.map_err(|_| Stop::Open(None));
        let found = self.a_try(A_GLANCE, |s| {
            while let Some(it) = s.a_proof_to_invert() {
                if let found @ Ok(_) = s.in_each_case(it, (goal.is, true), close) {
                    return found;
                }
            }
            Err(Stop::Open(None))
        });
        self.of_splits.glanced += u64::from(found.is_err()) * (self.steps() - began);
        found.ok()
    }

    /// A proof at hand in a family with no path constructor, whose indices' types name no other index; at most two on the way to a case.
    pub fn a_proof_to_invert(&mut self) -> Option<Split> {
        for k in 0..self.facts.all.len() * usize::from(self.way.inverted.0 < 2 && !self.ground) {
            let it = self.facts.all[k];
            let head = self.former(it.says);
            self.toil(1);
            let m = &*self.tc.m;
            let View::Data(d, ..) = m.view(head) else {
                continue;
            };
            let mut indices = m.tele(head, INDICES).iter().zip(0..);
            if d != self.kit.le.0
                && !m.indices(head).is_empty()
                && m.data(d).cons.iter().all(|c| c.dims == 0)
                && indices.all(|(&t, k)| !m.terms.mentions(t, 0, k))
                && self.splits.bounded.insert(Split::Family(it.says, it.by))
            {
                self.way.inverted.0 += 1;
                return Some(Split::Family(it.says, it.by));
            }
        }
        None
    }

    /// The split on a side of a denied equation that is not of numbers.
    fn a_denial_asks(&mut self) -> Option<Split> {
        for k in 0..self.denied().len() {
            let (a, b, ..) = self.denied()[k];
            self.toil(1);
            if self.forms_differ(a, b) || self.is_a_number(a) {
                continue;
            }
            if let Some(side) = self.side_to_split(a, b) {
                return Some(Split::Term(side));
            }
        }
        None
    }

    /// A side of an equation with no known form: flat data or, where a constructor of the text's stands on the other side, any plain data.
    pub fn side_to_split(&mut self, a: N, b: N) -> Option<N> {
        let unrolls = self.ground || self.way.stage.0 == UNROLLS;
        let asks = |s: &Self, n| unrolls && s.form(n).is_some_and(|it| s.node(it).of_the_text);
        let side = [(a, b), (b, a)].into_iter().find(|&(n, other)| {
            self.form(n).is_none() && (self.is_flat(n) || asks(self, other) && self.may_be_split(n))
        });
        side.map(|it| it.0)
    }

    /// They are known as values of two constructors, or as two numerals.
    pub fn forms_differ(&self, a: N, b: N) -> bool {
        let shown = |n| match self.head(n) {
            Head::Con(_) | Head::Num(_) | Head::Suc => Some(n),
            _ => self.form(n),
        };
        let (Some(x), Some(y)) = (shown(a), shown(b)) else {
            return false;
        };
        match (self.head(x), self.head(y)) {
            (Head::Con(c), Head::Con(d)) => c != d && self.has_no_paths(c),
            (Head::Num(j), Head::Num(k)) => j != k,
            (Head::Num(_), Head::Suc) => self.numeral(x).is_some_and(|it| it.is_zero()),
            (Head::Suc, Head::Num(_)) => self.numeral(y).is_some_and(|it| it.is_zero()),
            _ => false,
        }
    }

    pub fn known_apart(&mut self, a: N, b: N) -> bool {
        self.forms_differ(a, b) || self.is_denied(a, b)
    }

    /// Whether the term is of a type that may be split here.
    pub fn may_be_split(&mut self, n: N) -> bool {
        if self.splits.split.contains(&n) {
            return false;
        }
        let plain = self.kind_of_data(n)[0];
        let unrolled =
            plain && !self.ground && self.way.unrolled.0 >= UNROLLED && self.is_recursive(n);
        if unrolled {
            self.cut(Count::Unrolled);
        }
        plain && !unrolled
    }

    /// The statement lies in `Type 0`, which is as far as the theorems on cases reach.
    pub fn is_small(&mut self, it: St) -> bool {
        kept!(self.of_splits.small, it, {
            let (ty, zero) = (self.ty(it), self.tc.m.level_nat(0));
            self.tc.m.sort_of(self.cx.depth, ty) == Sort::Kan(zero)
        })
    }

    /// Its type, which is data, has a constructor with a field of the same declaration.
    pub fn is_recursive(&mut self, n: N) -> bool {
        self.kind_of_data(n)[1]
    }

    /// Its type is data with no index and no path.
    pub fn has_plain_cases(&mut self, n: N) -> bool {
        self.kind_of_data(n)[0]
    }

    /// Whether its type is data with no index and no path; and whether that is recursive.
    fn kind_of_data(&mut self, n: N) -> [bool; 2] {
        kept!(self.of_splits.kinds, n, {
            let ty = self.type_head(n);
            self.data_of(ty).map_or([false; 2], |(data, sort)| {
                let mut own =
                    (data.cons.iter().zip(&data.info().cons)).filter(|it| it.0.sort == sort);
                let indexed = !data.sorts[sort as usize].indices.is_empty();
                [
                    !indexed && data.cons.iter().all(|c| c.dims == 0),
                    own.any(|it| it.1.recs.iter().any(Option::is_some)),
                ]
            })
        })
    }

    /// A match with the same cases has waited on a term of which its subject is a field, or a field of a field, and these cases have
    /// not gone on to another term of the text, or to a closed one.
    fn comes_round(&mut self, n: N) -> bool {
        let (cases, mut on) = (self.kid(n, 1), self.kid(n, 0));
        while let Some(&above) = self.splits.field_of.get(&on) {
            let new = |it: &terms::Node| !it.of_the_text && it.val.flags() & OPEN != 0;
            let stays = |(&a, &b): (&N, &N)| a == b || new(self.node(a));
            let alike = |u| {
                matches!(self.head(u), Head::Elim(_))
                    && self.head(self.kid(u, 1)) == self.head(cases)
                    && (self.kids(cases).iter().zip(self.kids(self.kid(u, 1)))).all(stays)
            };
            if self.users(above).into_iter().any(alike) {
                return true;
            }
            on = above;
        }
        false
    }

    /// A split for this match would follow a recursion: its own or, until a late stage, one that comes round to it or, in
    /// `grind_qf`, has left it at its second turn.
    pub fn would_unroll(&mut self, n: N) -> bool {
        let (stage, left) = (
            self.way.stage.0,
            self.ground && self.computed.turns.get(n.0) > 1,
        );
        let waits = match self.ground {
            true => stage != UNROLLS || self.way.unrolled.0 >= UNROLLED,
            false => stage == 0,
        };
        self.is_recursive(self.kid(n, 0))
            && (self.recurs(n) || waits && (left || self.comes_round(n)))
    }

    /// Whether a case of the match names the induction hypothesis of a recursive field.
    pub fn recurs(&mut self, n: N) -> bool {
        let key = self.kid(n, 1);
        kept!(self.of_splits.recurs, key, {
            let View::Elim(_, _, cases, _) = self.view(self.node(n).val) else {
                return true;
            };
            let m = &mut *self.tc.m;
            let cases = m.open(cases);
            let (d, methods) = match m.kind(cases) {
                Kind::Cases => {
                    let Node::App(e, all) = m.node(m.text_in(cases)) else {
                        unreachable!("cases")
                    };
                    let Node::Elim(d, ..) = m.node(e) else {
                        unreachable!("an eliminator")
                    };
                    (d, Vec::from_iter(all.iter().map(|&t| Some(t))))
                }
                _ => {
                    let parts = m.parts(cases).from(2);
                    let text = |v| {
                        let v = m.open(v);
                        matches!(m.view(v), View::Lam(..)).then(|| m.text_in(v))
                    };
                    let all = Vec::from_iter(parts.iter().map(text));
                    (antt_values::DataId(m.aux(cases)), all)
                }
            };
            let data = m.data(d);
            let methods = &methods[data.params.len() + data.sorts.len()..];
            (data.info().cons.iter().zip(methods)).any(|(con, &method)| {
                let mut rest = method;
                for rec in &con.recs {
                    for hypothesis in [false, true]
                        .into_iter()
                        .take(1 + usize::from(rec.is_some()))
                    {
                        rest = match rest.map(|t| m.node(t)) {
                            Some(Node::Lam(_, body)) => Some(body),
                            _ => None,
                        };
                        if hypothesis && rest.is_none_or(|t| m.terms.mentions(t, 0, 1)) {
                            return true;
                        }
                    }
                }
                false
            })
        })
    }
}
