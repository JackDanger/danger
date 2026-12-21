// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lemke's dual simplex method in exact arithmetic, with Gomory's lexicographic rule: the least point at which rows hold over the
//! fractions, or a clash. Points are ordered by their last variable first, so the earliest variables carry what has to be carried.
//!
//! A *column* is a variable, or from `vars` on the value of a row. Only basic variables have a line in the tableau: a row is looked at
//! when one of its variables has moved, and taken in when it fails. So a row that never fails costs next to nothing.

use super::Constraint;
use crate::int::Int;
use std::borrow::Cow;
use std::cmp::{Ordering, Reverse};
use std::collections::BinaryHeap;
use std::rc::Rc;

/// The units of work in a step, and those of one product of short numbers.
pub const STEP: u64 = 256;
/// The units in which the means of the search get their shares.
pub const TURN: u64 = 64;
const PRODUCT: u64 = 8;
const NONE: u32 = u32::MAX;
/// From so many doubtful rows on, their order is looked to.
const MANY: usize = 24;

pub struct Stop;
pub type Go<T = ()> = Result<T, Stop>;
pub type Terms = Vec<(usize, Int)>;

/// What is left of the budget, in units, and what long numbers have taken.
pub struct Work {
    pub left: u64,
    pub long: u64,
}

impl Work {
    #[inline]
    pub fn pay(&mut self, units: u64) -> Go {
        let left = self.left.checked_sub(units);
        self.left = left.unwrap_or(0);
        left.map(drop).ok_or(Stop)
    }

    /// What `work` gives within so many units.
    pub fn within<T>(&mut self, share: u64, work: impl FnOnce(&mut Work) -> Go<T>) -> Option<T> {
        let kept = self.left.saturating_sub(share);
        self.left -= kept;
        let done = work(self).ok();
        self.left += kept;
        done
    }

    /// For a product, a quotient or a common divisor of the two, before it is made.
    #[inline]
    pub fn product(&mut self, a: &Int, b: &Int) -> Go {
        let long = match (a.words() as u64, b.words() as u64) {
            (1, 1) => 0,
            (a, b) => (a + 2) * (b + 2),
        };
        self.long += long.min(self.left);
        self.pay(PRODUCT + long)
    }

    #[inline]
    pub fn times(&mut self, a: &Int, b: &Int) -> Go<Int> {
        match a.to_i128() {
            Some(1) => self.pay(3 + b.words() as u64).map(|()| b.clone()),
            Some(-1) => self.pay(3 + b.words() as u64).map(|()| -b),
            _ => self.product(a, b).map(|()| a * b),
        }
    }

    pub fn gcd(&mut self, a: &Int, b: &Int) -> Go<Int> {
        if a.is_one() || b.is_one() {
            return Ok(Int::ONE);
        }
        let rounds = if a.words() + b.words() > 2 { 6 } else { 2 };
        (0..rounds).try_for_each(|_| self.product(a, b))?;
        Ok(a.gcd(b))
    }

    fn lcm(&mut self, a: &Int, b: &Int) -> Go<Int> {
        let g = self.gcd(a, b)?;
        self.times(a, &b.div_exact(&g))
    }

    /// `m·a + k·b`, of sorted terms, without the term at `but`.
    pub fn mixed(
        &mut self,
        (m, a): (&Int, &[(usize, Int)]),
        (k, b): (&Int, &[(usize, Int)]),
        but: usize,
    ) -> Go<Terms> {
        let (mut all, mut rest) = (Vec::with_capacity(a.len() + b.len()), a.iter().peekable());
        for (x, of_b) in b {
            while let Some(it) = rest.next_if(|it| it.0 < *x) {
                all.extend((it.0 != but).then_some((it.0, self.times(m, &it.1)?)));
            }
            let mut sum = self.times(k, of_b)?;
            if let Some(it) = rest.next_if(|it| it.0 == *x) {
                sum = &sum + &self.times(m, &it.1)?;
            }
            all.extend((!sum.is_zero() && *x != but).then_some((*x, sum)));
        }
        for it in rest.filter(|it| it.0 != but) {
            all.push((it.0, self.times(m, &it.1)?));
        }
        Ok(all)
    }
}

pub fn at(terms: &[(usize, Int)], x: usize) -> Option<&Int> {
    let place = terms.binary_search_by_key(&x, |it| it.0);
    place.ok().map(|k| &terms[k].1)
}

/// `d` times a number is `c + Σ k·column`; `d` is above 0, and all columns stand at 0.
#[derive(Clone)]
pub struct Line {
    pub d: Int,
    pub c: Int,
    a: Terms,
}

impl Line {
    pub fn whole(c: Int) -> Line {
        let (d, a) = (Int::ONE, Vec::new());
        Line { d, c, a }
    }

    fn at(&self, column: usize) -> Option<&Int> {
        at(&self.a, column)
    }

    /// With `by` put for the column, of which it has `k`.
    fn with(&self, column: usize, k: &Int, by: &Line, work: &mut Work) -> Go<Line> {
        work.pay(16)?;
        let g = work.gcd(&by.d, k)?;
        let (m, k) = (by.d.div_exact(&g), k.div_exact(&g));
        let c = &work.times(&m, &self.c)? + &work.times(&k, &by.c)?;
        let a = work.mixed((&m, &self.a), (&k, &by.a), column)?;
        let d = work.times(&m, &self.d)?;
        Line { d, c, a }.lowest(work)
    }

    /// In lowest terms.
    fn lowest(mut self, work: &mut Work) -> Go<Line> {
        let mut g = work.gcd(&self.d, &self.c)?;
        let mut parts = Vec::with_capacity(if g.is_one() { 0 } else { self.a.len() });
        while !g.is_one()
            && let Some((_, k)) = self.a.get(parts.len())
        {
            work.product(k, &g)?;
            let part = k.div_floor(&g);
            if work.times(&g, &part)? == *k {
                parts.push(part);
            } else {
                g = work.gcd(&g, k)?;
                parts.clear();
            }
        }
        (self.a.iter_mut().zip(parts)).for_each(|(it, part)| it.1 = part);
        (self.d, self.c) = (self.d.div_exact(&g), self.c.div_exact(&g));
        Ok(self)
    }

    fn add(&mut self, column: usize, k: &Int) {
        match self.a.binary_search_by_key(&column, |it| it.0) {
            Ok(j) => {
                self.a[j].1 = &self.a[j].1 + k;
                if self.a[j].1.is_zero() {
                    self.a.remove(j);
                }
            }
            Err(j) => self.a.insert(j, (column, k.clone())),
        }
    }
}

/// The basic variables in order, with their lines.
pub type Basis = Vec<(usize, Rc<Line>)>;

pub struct Tableau<'a> {
    vars: usize,
    given: &'a [Constraint],
    /// rows that are numbered after the given ones, and those of them that are in force
    pub more: Vec<Constraint>,
    pub in_force: Vec<usize>,
    pub basis: Basis,
    /// of each variable: its place among the lines; where the list of the given rows that name it begins
    place: Vec<u32>,
    from: Vec<u32>,
    named_in: Vec<u32>,
    /// the given rows that may fail: the lightest first, and of those the one that asks most
    doubtful: BinaryHeap<Reverse<(u32, i128, u32)>>,
    is_doubtful: Vec<bool>,
    /// rows that wait for one that moves a variable of theirs, and of each row whether it has waited
    waiting: Vec<usize>,
    has_waited: Vec<bool>,
    /// The equations that were taken in. They have no column, since they stay at 0: a clash finds their factors from `steps`.
    equations: Vec<usize>,
    steps: Vec<Step>,
}

/// An equation without the leading variables of those before it: `m` times the given one, and so many times each of those.
struct Step {
    lead: usize,
    a: Terms,
    m: Int,
    less: Terms,
}

impl<'a> Tableau<'a> {
    pub fn new(given: &'a [Constraint], vars: usize, work: &mut Work) -> Go<Self> {
        let mut from = vec![0; vars + 2];
        let all = || {
            given
                .iter()
                .zip(0..)
                .flat_map(|(row, i)| row.a.iter().map(move |it| (it.0, i)))
        };
        all().for_each(|(x, _)| from[x + 2] += 1);
        (2..from.len()).for_each(|x| from[x] += from[x - 1]);
        let mut named_in = vec![0; from[vars + 1] as usize];
        work.pay(named_in.len() as u64 + 2 * given.len() as u64 + vars as u64 / 8)?;
        for (x, i) in all() {
            named_in[from[x + 1] as usize] = i;
            from[x + 1] += 1;
        }
        let mut it = Tableau {
            vars,
            given,
            more: Vec::new(),
            in_force: Vec::new(),
            basis: Vec::new(),
            place: vec![NONE; vars],
            from,
            named_in,
            doubtful: BinaryHeap::new(),
            is_doubtful: vec![false; given.len()],
            waiting: Vec::new(),
            has_waited: vec![false; given.len()],
            equations: Vec::new(),
            steps: Vec::new(),
        };
        for (i, row) in given.iter().enumerate() {
            if row.c.is_neg() || row.eq && !row.c.is_zero() {
                it.doubt(i);
            }
        }
        Ok(it)
    }

    pub fn row(&self, i: usize) -> &Constraint {
        (self.given.get(i)).unwrap_or_else(|| &self.more[i - self.given.len()])
    }

    /// The given rows that name the variable.
    pub fn naming(&self, x: usize) -> impl Iterator<Item = usize> {
        let all = &self.named_in[self.from[x] as usize..self.from[x + 1] as usize];
        all.iter().map(|&i| i as usize)
    }

    fn weight(&self, i: usize) -> u32 {
        let row = &self.given[i];
        let words = (row.a.iter()).fold(row.c.words(), |sum, it| sum + 4 * it.1.words() - 3);
        words.min(NONE as usize) as u32
    }

    fn doubt(&mut self, i: usize) {
        if !std::mem::replace(&mut self.is_doubtful[i], true) {
            let short = self.given[i].c.to_i128().unwrap_or(0).min(0);
            self.doubtful
                .push(Reverse((self.weight(i), short, i as u32)));
        }
    }

    /// Goes back to a basis at which all given rows held.
    pub fn take_up(&mut self, basis: Basis, work: &mut Work) -> Go {
        work.pay(2 * (basis.len() + self.basis.len()) as u64)?;
        (self.basis.iter()).for_each(|it| self.place[it.0] = NONE);
        (basis.iter().zip(0..)).for_each(|(it, k)| self.place[it.0] = k);
        (self.doubtful.drain()).for_each(|it| self.is_doubtful[it.0.2 as usize] = false);
        self.waiting.clear();
        self.basis = basis;
        Ok(())
    }

    pub fn line(&self, x: usize) -> Option<&Line> {
        Some(&*self.basis.get(self.place[x] as usize)?.1)
    }

    /// The value of `c + Σ k·x` at the point, as a numerator and a denominator. `c` is not copied if no variable has moved.
    pub fn value<'c>(
        &self,
        c: &'c Int,
        a: &[(usize, Int)],
        work: &mut Work,
    ) -> Go<(Cow<'c, Int>, Int)> {
        self.along(c, a, None, work)
    }

    /// The same; or with the rate at which each basic variable changes along the column in place of its value.
    fn along<'c>(
        &self,
        c: &'c Int,
        a: &[(usize, Int)],
        column: Option<usize>,
        work: &mut Work,
    ) -> Go<(Cow<'c, Int>, Int)> {
        let (mut n, mut d) = (Cow::Borrowed(c), Int::ONE);
        work.pay(2 + a.len() as u64)?;
        for (x, k) in a {
            let Some(line) = self.line(*x) else { continue };
            let its = column.map_or(Some(&line.c), |it| line.at(it));
            let Some(its) = its.filter(|it| !it.is_zero()) else {
                continue;
            };
            let mut more = work.times(k, its)?;
            if line.d != d {
                let g = work.gcd(&line.d, &d)?;
                let m = line.d.div_exact(&g);
                more = work.times(&more, &d.div_exact(&g))?;
                (n, d) = (Cow::Owned(work.times(&n, &m)?), work.times(&d, &m)?);
            }
            work.pay(n.words() as u64)?;
            n = Cow::Owned(&*n + &more);
        }
        Ok((n, d))
    }

    pub fn is_a_fraction(&self, a: &[(usize, Int)], work: &mut Work) -> Go<bool> {
        let broken = |it: &&(usize, Int)| self.line(it.0).is_some_and(|it| !it.d.is_one());
        work.pay(a.len() as u64)?;
        let a = Vec::from_iter(a.iter().filter(broken).cloned());
        let (n, d) = self.value(&Int::ZERO, &a, work)?;
        work.product(&n, &d).map(|()| !n.rem_euclid(&d).is_zero())
    }

    /// If the row fails: whether its value has to rise.
    fn fails(&self, i: usize, work: &mut Work) -> Go<Option<bool>> {
        let row = self.row(i);
        let n = self.value(&row.c, &row.a, work)?.0;
        Ok((n.is_neg() || row.eq && n.is_pos()).then_some(n.is_neg()))
    }

    /// A failing inequality that may raise a variable which works against this row. To take it first keeps the lines of a chain from being
    /// written again at each link.
    fn before(&mut self, i: usize, up: bool, work: &mut Work) -> Go<Option<(usize, bool)>> {
        if self.doubtful.len() < MANY
            || i >= self.given.len()
            || std::mem::replace(&mut self.has_waited[i], true)
        {
            return Ok(None);
        }
        let against = self.given[i].a.iter().filter(|it| it.1.is_neg() == up);
        for (x, _) in against.filter(|it| self.place[it.0] == NONE) {
            for j in self.naming(*x) {
                work.pay(2)?;
                if self.is_doubtful[j]
                    && !self.given[j].eq
                    && !self.has_waited[j]
                    && self.weight(j) <= 2 * self.weight(i)
                    && let Some(up) = self.fails(j, work)?
                    && at(&self.given[j].a, *x).is_some_and(|k| k.is_pos() == up)
                {
                    return Ok(Some((j, up)));
                }
            }
        }
        Ok(None)
    }

    /// A column that is out of its bounds, with its line; that of a variable is taken out of the basis.
    fn failing(&mut self, work: &mut Work) -> Go<Option<(usize, Line)>> {
        work.pay(self.basis.len() as u64 / 2)?;
        if let Some(k) = self.basis.iter().position(|it| it.1.c.is_neg()) {
            return Ok(Some(self.taken_out(k)));
        }
        let mut more = 0;
        let i = loop {
            let next = self.waiting.pop().map(|i| Reverse((0, 0, i as u32)));
            let mut i = match next.or_else(|| self.doubtful.pop()) {
                Some(Reverse((.., i))) => {
                    self.is_doubtful[i as usize] = false;
                    i as usize
                }
                None if more == self.in_force.len() => return Ok(None),
                None => {
                    more += 1;
                    self.in_force[more - 1]
                }
            };
            if let Some(mut up) = self.fails(i, work)? {
                while let Some(first) = self.before(i, up, work)? {
                    self.waiting.push(i);
                    (i, up) = first;
                }
                break i;
            }
        };
        let line = self.line_of(&self.row(i).c, &self.row(i).a, work)?;
        Ok(Some((self.vars + i, line)))
    }

    fn taken_out(&mut self, k: usize) -> (usize, Line) {
        let (x, line) = self.basis.remove(k);
        self.place[x] = NONE;
        self.placed(k);
        (x, Rc::unwrap_or_clone(line))
    }

    /// Moves from a point at which all rows hold to one at which the form is greatest: Dantzig's simplex method, by Bland's rule.
    /// If there is none: a direction in which it grows. The basis is then none from which to [`Tableau::settle`].
    pub fn raise(&mut self, a: &[(usize, Int)], work: &mut Work) -> Go<Option<Terms>> {
        while let Some(&(into, _)) =
            (self.line_of(&Int::ZERO, a, work)?.a.iter()).find(|it| it.1.is_pos())
        {
            let moves = |it: &&(usize, Rc<Line>)| it.1.at(into).is_some();
            let moved = self.basis.iter().filter(moves).map(|it| it.0);
            let moved = Vec::from_iter(moved.chain((into < self.vars).then_some(into)));
            let mut rows = Vec::from_iter(moved.iter().flat_map(|&x| self.naming(x)));
            rows.sort_unstable();
            rows.dedup();
            rows.extend(&self.in_force);
            work.pay(4 * (rows.len() + self.basis.len()) as u64)?;
            // (how far it can go, as a fraction, and the column that stops it)
            let mut least: Option<(Int, Int, usize)> = None;
            let mut stops = |room: Int, rate: Int, column, work: &mut Work| {
                let sooner = match &least {
                    Some((n, d, _)) => work.times(&room, d)? < work.times(n, &rate)?,
                    None => true,
                };
                least = sooner.then_some((room, rate, column)).or(least.take());
                Ok(())
            };
            for (x, line) in &self.basis {
                if let Some(k) = line.at(into).filter(|k| k.is_neg()) {
                    stops(line.c.clone(), -k, *x, work)?;
                }
            }
            for i in rows {
                let row = self.row(i);
                let own = at(&row.a, into).unwrap_or(&Int::ZERO);
                let (slope, d) = self.along(own, &row.a, Some(into), work)?;
                if slope.is_neg() || row.eq && slope.is_pos() {
                    let (room, e) = self.value(&row.c, &row.a, work)?;
                    let (room, rate) = (work.times(&room, &d)?, work.times(&slope.abs(), &e)?);
                    stops(room, rate, self.vars + i, work)?;
                }
            }
            let Some((.., out)) = least else {
                let lines = moved.iter().filter_map(|&x| self.line(x));
                let d = lines
                    .map(|it| &it.d)
                    .try_fold(Int::ONE, |d, its| work.lcm(&d, its))?;
                let rate = |&x: &usize| match self.line(x) {
                    Some(it) => work.times(it.at(into).expect("it moves"), &d.div_exact(&it.d)),
                    None => Ok(d.clone()),
                };
                let along = moved.iter().map(rate).collect::<Go<Vec<_>>>()?;
                return Ok(Some(collected(moved.into_iter().zip(along).collect())));
            };
            let (out, line) = match out {
                x if x < self.vars => self.taken_out(self.place[x] as usize),
                out => {
                    let row = self.row(out - self.vars);
                    (out, self.line_of(&row.c, &row.a, work)?)
                }
            };
            self.pivot(out, line, into, work)?;
        }
        Ok(None)
    }

    /// `c + Σ k·x` by the columns.
    fn line_of(&self, c: &Int, all: &[(usize, Int)], work: &mut Work) -> Go<Line> {
        work.pay((c.words() + 4 * all.len()) as u64)?;
        let mut d = Int::ONE;
        for by in all.iter().filter_map(|it| self.line(it.0)) {
            if !by.d.is_one() && by.d != d {
                d = work.lcm(&d, &by.d)?;
            }
        }
        let (mut c, mut a) = (work.times(&d, c)?, Vec::new());
        for (x, k) in all {
            let Some(by) = self.line(*x) else {
                a.push((*x, work.times(&d, k)?));
                continue;
            };
            let k = work.times(&d.div_exact(&by.d), k)?;
            c = &c + &work.times(&k, &by.c)?;
            for (column, its) in &by.a {
                a.push((*column, work.times(&k, its)?));
            }
        }
        work.pay(2 * a.len() as u64)?;
        let a = collected(a);
        Line { d, c, a }.lowest(work)
    }

    fn is_fixed(&self, column: usize) -> bool {
        column >= self.vars && self.row(column - self.vars).eq
    }

    /// The column by which the line is mended at the least cost: that along which the last variable that tells them apart grows least.
    fn entering(&self, line: &Line, work: &mut Work) -> Go<Option<usize>> {
        let mut all = Vec::from_iter(line.a.iter().filter(|it| it.1.is_pos() == line.c.is_neg()));
        let mut own = all.partition_point(|it| it.0 < self.vars);
        work.pay(line.a.len() as u64)?;
        for (x, by) in self.basis.iter().rev() {
            while all.len() > 1 && own > 0 && all[own - 1].0 > *x {
                own -= 1;
                all.remove(own);
            }
            if all.len() < 2 {
                break;
            }
            work.pay(2 * all.len() as u64)?;
            let (mut least, mut kept) = (by.at(all[0].0).unwrap_or(&Int::ZERO), 1);
            for j in 1..all.len() {
                let slope = by.at(all[j].0).unwrap_or(&Int::ZERO);
                let order = match slope.signum().cmp(&least.signum()) {
                    Ordering::Equal if !slope.is_zero() => {
                        let [new, old] = [(slope, &all[0].1), (least, &all[j].1)];
                        (work.times(new.0, &new.1.abs())?).cmp(&work.times(old.0, &old.1.abs())?)
                    }
                    order => order,
                };
                if order.is_lt() {
                    (least, kept) = (slope, 0);
                }
                if order.is_le() {
                    all[kept] = all[j];
                    kept += 1;
                }
            }
            all.truncate(kept);
            own = all.partition_point(|it| it.0 < self.vars);
        }
        Ok(all
            .get(if own == all.len() { 0 } else { own })
            .map(|it| it.0))
    }

    /// Notes the places of the lines from this one on.
    fn placed(&mut self, from: usize) {
        (self.basis[from..].iter().zip(from as u32..)).for_each(|(it, k)| self.place[it.0] = k);
    }

    fn pivot(&mut self, out: usize, mut line: Line, into: usize, work: &mut Work) -> Go {
        let j = line
            .a
            .binary_search_by_key(&into, |it| it.0)
            .expect("a column of the line");
        let k = line.a.remove(j).1;
        if !self.is_fixed(out) {
            line.add(out, &-&line.d);
        } else {
            self.takes(out - self.vars);
        }
        if k.is_pos() {
            line.c = -line.c;
            (line.a.iter_mut()).for_each(|it| it.1 = -&it.1);
        }
        line.d = k.abs();
        work.pay((16 + 3 * line.a.len() + 2 * self.basis.len()) as u64)?;
        let mut moved = Vec::from_iter([out, into].into_iter().filter(|x| *x < self.vars));
        for (x, its) in &mut self.basis {
            if let Some(k) = its.at(into) {
                *its = Rc::new(its.with(into, k, &line, work)?);
                moved.push(*x);
            }
        }
        if into < self.vars {
            let k = self.basis.partition_point(|it| it.0 < into);
            self.basis.insert(k, (into, Rc::new(line)));
            self.placed(k);
        }
        for x in moved {
            let (from, to) = (self.from[x], self.from[x + 1]);
            work.pay(u64::from(to - from))?;
            (from..to).for_each(|k| self.doubt(self.named_in[k as usize] as usize));
        }
        Ok(())
    }

    /// Moves to the least point at which the given rows and those in force hold. If there is none: rows and their factors.
    pub fn settle(&mut self, work: &mut Work) -> Go<Option<Terms>> {
        while let Some((out, line)) = self.failing(work)? {
            match self.entering(&line, work)? {
                Some(into) => self.pivot(out, line, into, work)?,
                None => return self.clash(out, line, work).map(Some),
            }
        }
        Ok(None)
    }

    /// `m·a` and so many times each step, which together name no leading variable.
    fn without_leads(&self, mut a: Terms, work: &mut Work) -> Go<(Terms, Int, Terms)> {
        let (mut m, mut less) = (Int::ONE, Terms::new());
        work.pay(2 * self.steps.len() as u64)?;
        for (j, step) in self.steps.iter().enumerate() {
            let (Some(k), Some(lead)) = (at(&a, step.lead), at(&step.a, step.lead)) else {
                continue;
            };
            let g = work.gcd(k, lead)?;
            let (times, k) = (lead.abs().div_exact(&g), k.div_exact(&g));
            let k = if lead.is_pos() { -k } else { k };
            a = work.mixed((&times, &a), (&k, &step.a), usize::MAX)?;
            for it in less.iter_mut().filter(|_| !times.is_one()) {
                it.1 = work.times(&times, &it.1)?;
            }
            m = work.times(&times, &m)?;
            less.push((j, k));
        }
        Ok((a, m, less))
    }

    /// `d·out - Σ k·column` is the constant `c` where the equations hold.
    fn clash(&mut self, out: usize, mut line: Line, work: &mut Work) -> Go<Terms> {
        line.add(out, &-&line.d);
        if line.c.is_neg() {
            (line.a.iter_mut()).for_each(|it| it.1 = -&it.1);
        }
        self.completed(line.a, work)
    }

    pub fn column(&self, row: usize) -> usize {
        self.vars + row
    }

    /// The equation may serve in a clash.
    pub fn takes(&mut self, i: usize) {
        if !self.equations.contains(&i) {
            self.equations.push(i);
        }
    }

    /// Of sorted columns with factors, whose sum is a constant below 0 where the equations hold: the rows, and the equations, with theirs.
    pub fn completed(&mut self, mut sum: Terms, work: &mut Work) -> Go<Terms> {
        let mut all = sum.split_off(sum.partition_point(|it| it.0 < self.vars));
        (all.iter_mut()).for_each(|it| it.0 -= self.vars);
        if !self.equations.is_empty() {
            for k in self.steps.len()..self.equations.len() {
                let (a, m, less) =
                    self.without_leads(self.given[self.equations[k]].a.clone(), work)?;
                let least = a.iter().rev().min_by_key(|it| it.1.bits());
                let lead = least.map_or(usize::MAX, |it| it.0);
                self.steps.push(Step { lead, a, m, less });
            }
            for (i, k) in &all {
                for (x, its) in &self.row(*i).a {
                    sum.push((*x, work.times(k, its)?));
                }
            }
            let (_, m, less) = self.without_leads(collected(sum), work)?;
            for it in &mut all {
                it.1 = work.times(&m, &it.1)?;
            }
            let mut of_steps = vec![Int::ZERO; self.steps.len()];
            less.into_iter().for_each(|(j, k)| of_steps[j] = k);
            while let Some(k) = of_steps.pop() {
                let step = &self.steps[of_steps.len()];
                for (j, its) in step.less.iter().filter(|_| !k.is_zero()) {
                    of_steps[*j] = &of_steps[*j] + &work.times(&k, its)?;
                }
                all.push((self.equations[of_steps.len()], work.times(&k, &step.m)?));
            }
            all = collected(all);
        }
        let g = (all.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        (all.iter_mut()).for_each(|it| it.1 = it.1.div_exact(&g));
        Ok(all)
    }
}

/// Sorted, with like terms added up.
pub fn collected(mut all: Terms) -> Terms {
    all.sort_by_key(|it| it.0);
    all.dedup_by(|later, first| {
        let same = later.0 == first.0;
        if same {
            first.1 = &first.1 + &later.1;
        }
        same
    });
    all.retain(|it| !it.1.is_zero());
    all
}
