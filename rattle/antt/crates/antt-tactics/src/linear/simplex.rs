// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Branch and bound (Land and Doig) over the dual simplex method. Where the least point has fractions, the means are, in turn: rows
//! rounded on the lattice of the equations; a few splits on variables; bounds in coordinates that suit the rows; splits on the narrow
//! forms, which come to an end. Now and then the narrowest of these are rounded, and those with one value left are set aside.

use super::front::Front;
use super::lattice::{Is, Lattice};
use super::narrow::{Bounds, Fact, Narrow, bounds, narrow};
use super::tableau::{Basis, Go, Line, STEP, TURN, Tableau, Terms, Work, collected};
use super::{Answer, Block, Constraint, Refutation, Spent};
use crate::int::Int;
use std::cmp::Ordering;
use std::rc::Rc;

pub fn decide(all: &[Constraint], vars: usize, most: u64) -> (Answer, Spent) {
    // (the first look at each row is paid by whoever has made it)
    let free = FREE * all.len() as u64;
    let whole = most.saturating_mul(STEP).saturating_add(free);
    let mut work = Work {
        left: whole,
        long: 0,
    };
    let fails = |row: &Constraint| row.c.is_neg() || row.eq && !row.c.is_zero();
    let asked = |work: &mut Work| {
        work.pay(all.len() as u64)?;
        if !all.iter().any(fails) {
            return Ok(Answer::Values(vec![Int::ZERO; vars]));
        }
        let front = Front::of(all, vars, work)?;
        let answer = answer(&front.rows, front.least.len(), work)?;
        front.back(all, answer, work)
    };
    let answer = asked(&mut work).unwrap_or(Answer::Stopped);
    let steps = (whole - work.left).saturating_sub(free).div_ceil(STEP);
    let long = steps.min(work.long / STEP);
    (answer, Spent { steps, long })
}

/// A split has two sides, `2·split` and `2·split + 1`, which are also the places of their rows in `Tableau::more`.
type Side = usize;

struct Split {
    under: Option<Side>,
    /// the proofs of its sides
    done: [Option<usize>; 2],
    /// what it stands under has been refuted
    idle: bool,
    /// how many splits it stands under
    depth: usize,
    /// One side has been refuted, so the other holds under this side, which may lie further up.
    holds: Option<Option<Side>>,
    /// of each side, the sides that so hold under it
    known: [Vec<Side>; 2],
    /// of a fact: the columns that refute its denial, and whether a later fact says more
    why: Terms,
    spare: bool,
    /// the narrow form on which it is
    on: Option<usize>,
}

enum Why {
    Clash(Terms),
    Split(usize),
}

struct Proof {
    why: Why,
    /// the sides on which it rests, in order
    rests_on: Vec<Side>,
    /// how deep its blocks nest
    nests: u32,
}

struct Search<'a> {
    given: usize,
    vars: usize,
    t: Tableau<'a>,
    splits: Vec<Split>,
    proofs: Vec<Proof>,
    open: Vec<Open>,
    /// the basis at which the given rows first held
    root: Basis,
    /// the sides that hold under none
    known: Vec<Side>,
    /// the least point at whole numbers so far
    best: Option<Basis>,
}

/// A side to look at, or the whole.
struct Open {
    side: Option<Side>,
    /// It has no point below that of this basis. If a variable is named, each of its points is greater in a later variable.
    from: Basis,
    past: Option<usize>,
    /// it is split without a look at the others
    due: bool,
}

/// The order of two such lower bounds.
fn order(a: (&Basis, Option<usize>), b: (&Basis, Option<usize>), work: &mut Work) -> Go<Ordering> {
    let (last, past) = (a.1.cmp(&b.1), a.1.max(b.1));
    let counts = |it: &&(usize, Rc<Line>)| !it.1.c.is_zero() && Some(it.0) > past;
    let [mut a, mut b] = [a, b].map(|it| it.0.iter().rev().filter(counts));
    loop {
        work.pay(2)?;
        let order = match (a.next(), b.next()) {
            (Some(a), Some(b)) if a.0 == b.0 && Rc::ptr_eq(&a.1, &b.1) => continue,
            (Some(a), Some(b)) if a.0 == b.0 => (work
                .times(&a.1.d, &b.1.c)?
                .cmp(&work.times(&b.1.d, &a.1.c)?))
            .reverse(),
            (None, None) => return Ok(last),
            (a, b) => a.map(|it| it.0).cmp(&b.map(|it| it.0)),
        };
        if order.is_ne() {
            return Ok(order);
        }
    }
}

fn values(at: &Basis, vars: usize) -> Answer {
    let mut all = vec![Int::ZERO; vars];
    (at.iter()).for_each(|(x, line)| all[*x] = line.c.div_floor(&line.d));
    Answer::Values(all)
}

/// Where to branch.
struct Forms {
    lattice: Lattice,
    rows: Vec<usize>,
    /// the columns of the variables, then of the inequalities, by the first coordinates
    items: Vec<(usize, Int, Terms)>,
    /// a column whose value is `rest + g·form`, with `rest` below `g`
    rounded: Vec<(usize, [Int; 2], Terms)>,
    bounds: Option<Bounds>,
    narrow: Option<Narrow>,
}

enum On {
    Rounds(Fact),
    /// the place of a narrow form, the second side, and the side on which the point lies, if it does
    Narrow(usize, Constraint, Option<usize>),
    Last(usize),
}

/// The work for each row that is not counted.
const FREE: u64 = 32;
/// How many splits on variables are tried, at most, before the bounds are looked at, and before the narrow forms are sought.
const FIRST: [usize; 2] = [3, 12];
/// How many splits on narrow forms, beside one for each, are made before these are chosen anew.
const PATIENCE: usize = 24;
/// After how many of those splits the narrowest forms are first rounded, and after how many more again.
const PEELED: [usize; 2] = [8, 20];
/// The steps that may go into smaller values: so many, and as many as were spent to find the first, up to so many.
const SMALLER: [u64; 2] = [100, 400];

/// The refutation by an equation whose constant is no multiple of the common divisor of its coefficients. It is sought first where
/// these are long, and pivots dear; but not so long that the divisor is.
fn indivisible(all: &[Constraint], work: &mut Work) -> Go<Option<Refutation>> {
    let long = |it: &Constraint| it.a.iter().map(|it| it.1.bits()).max() >= Some(64);
    let may_be = |it: &Constraint| {
        it.eq && long(it) && it.a.iter().all(|it| (2..4096).contains(&it.1.bits()))
    };
    for (i, row) in all.iter().enumerate().filter(|it| may_be(it.1)) {
        let g = (row.a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        work.product(&row.c, &g)?;
        if g > Int::ONE && !row.c.rem_euclid(&g).is_zero() {
            let a = row.a.iter().map(|(x, k)| (*x, k.div_exact(&g))).collect();
            let (c, given) = (row.c.div_floor(&g), all.len());
            let block = |claims, k| Block {
                claims,
                clash: vec![(i, Int::from(k)), (given, g.clone())],
            };
            let claim = Constraint { c, a, eq: false };
            let blocks = vec![block(vec![(claim, 1)], -1), block(Vec::new(), 1)];
            return Ok(Some(Refutation { given, blocks }));
        }
    }
    Ok(None)
}

fn answer(all: &[Constraint], vars: usize, work: &mut Work) -> Go<Answer> {
    if let Some(it) = indivisible(all, work)? {
        return Ok(Answer::Refuted(it));
    }
    let (whole, t) = (work.left, Tableau::new(all, vars, work)?);
    let (splits, proofs, open, root, known, best) = Default::default();
    let given = all.len();
    let mut s = Search {
        given,
        vars,
        t,
        splits,
        proofs,
        open,
        root,
        known,
        best,
    };
    if let Some(clash) = s.t.settle(work)? {
        return Ok(Answer::Refuted(
            s.closed(None, clash, work)?.expect("the whole"),
        ));
    }
    if s.fractions().next().is_none() {
        return Ok(values(&s.t.basis, vars));
    }
    s.root = s.t.basis.clone();
    let (before, mut forms) = (work.left, s.forms(work)?);
    let soon = 2 * (before - work.left) + 40 * TURN;
    if let Some(done) = s.search(&mut forms, soon, work)? {
        return Ok(Answer::Refuted(done));
    }
    let share = (whole - work.left).min(SMALLER[1] * TURN) + SMALLER[0] * TURN;
    work.within(share, |work| s.search(&mut forms, 0, work));
    Ok(values(&s.best.expect("values"), vars))
}

impl Search<'_> {
    /// Until all is refuted, or the first values are found; after that, until none can be smaller. `soon`: the work after which the
    /// bounds are looked at.
    fn search(&mut self, forms: &mut Forms, soon: u64, work: &mut Work) -> Go<Option<Refutation>> {
        let first = self.best.is_none();
        let free = forms.lattice.is.iter().filter(|it| **it == Is::Free);
        let share = 3 * TURN * (free.count() as u64).pow(2);
        let (mut here, mut tried, began) = (first.then_some(None), 0, work.left);
        // (the splits on narrow forms since they were chosen, how often they were, and when they are next rounded)
        let (mut narrowly, mut chosen, mut peel) = (0, 0, PEELED[0]);
        loop {
            if let Some(mut side) = here {
                if let Some(narrow) = &mut forms.narrow
                    && narrowly >= peel
                {
                    // (first for the whole, then for the side in hand)
                    if (chosen, peel) == (0, PEELED[0]) {
                        if let Some(clash) = self.anew(work)? {
                            return self.closed(None, clash, work);
                        }
                        (side, self.open) = (None, Vec::new());
                    }
                    peel = narrowly + PEELED[1];
                    if let done @ Some(_) = self.peeled(side, narrow, &forms.lattice, work)? {
                        return Ok(done);
                    }
                    (self.splits.iter_mut()).for_each(|it| it.on = None);
                    here = None;
                    continue;
                }
                if let Some(narrow) = &mut forms.narrow
                    && narrowly >= (narrow.forms.len() + PATIENCE) << chosen
                {
                    (narrowly, chosen, peel) = (0, chosen + 1, PEELED[0]);
                    // (by turns for the whole, and for the side in hand)
                    if chosen % 2 == 1 {
                        if let Some(clash) = self.anew(work)? {
                            return self.closed(None, clash, work);
                        }
                        (side, self.open) = (None, Vec::new());
                    }
                    let (before, it) = (work.left, &forms.lattice);
                    let middle = narrow.sharpen(&mut self.t, it, work)?;
                    (self.splits.iter_mut()).for_each(|it| it.on = None);
                    let share = (before - work.left) / 8;
                    self.best = work.within(share, |work| self.far(forms, middle, work));
                    if self.best.is_some() {
                        self.is_due(side);
                        return Ok(None);
                    }
                }
                let spent = began - work.left;
                let to_bounds =
                    forms.bounds.is_none() && (tried >= FIRST[0] || tried > 0 && spent > soon);
                let to_narrow =
                    forms.bounds.is_some() && (tried >= FIRST[1] || spent > share + 2 * work.long);
                match (self.form(forms, first, work)?, &forms.narrow) {
                    (None, _) => self.best = Some(self.t.basis.clone()),
                    (Some(On::Last(_)), Some(_)) if first => {
                        self.best = Some(self.far(forms, Vec::new(), work)?)
                    }
                    (Some(On::Last(_)), None) if first && to_bounds => {
                        self.is_due(side);
                        if let Some(clash) = self.bounded(forms, work)? {
                            return self.closed(None, clash, work);
                        }
                    }
                    (Some(On::Last(_)), None) if first && to_narrow => {
                        if let Some(clash) = self.anew(work)? {
                            return self.closed(None, clash, work);
                        }
                        self.open.clear();
                        self.is_due(None);
                        let bounds = forms.bounds.take().expect("they come first");
                        let it = narrow(bounds, &mut self.t, &mut forms.lattice, work)?;
                        forms.narrow = Some(it);
                    }
                    (Some(On::Rounds(fact)), _) => {
                        self.knows(fact);
                        self.is_due(side);
                    }
                    (Some(On::Narrow(j, row, holds)), _) => {
                        narrowly += 1;
                        self.split(side, row, holds.map(|it| (it, usize::MAX)));
                        self.splits.last_mut().expect("just made").on = Some(j);
                    }
                    (Some(On::Last(x)), _) => {
                        tried += 1;
                        let row = self.above(vec![(x, Int::ONE)], work)?;
                        self.split(side, row, Some((1, x)));
                    }
                }
                if first && self.best.is_some() {
                    return Ok(None);
                }
            }
            let Some((side, due)) = self.next(first && forms.narrow.is_some(), work)? else {
                return Ok(None);
            };
            here = None;
            match self.t.settle(work)? {
                Some(clash) if first => {
                    if let done @ Some(_) = self.closed(side, clash, work)? {
                        return Ok(done);
                    }
                }
                Some(_) => {}
                None if due => here = self.is_less((&self.t.basis, None), work)?.then_some(side),
                None => self.is_due(side),
            }
        }
    }

    /// The side is to be split, from the basis in hand.
    fn is_due(&mut self, side: Option<Side>) {
        let (from, past, due) = (self.t.basis.clone(), None, true);
        self.open.push(Open {
            side,
            from,
            past,
            due,
        });
    }

    /// Takes in what the bounds say in good coordinates, which may be a clash.
    fn bounded(&mut self, forms: &mut Forms, work: &mut Work) -> Go<Option<Terms>> {
        let items = std::mem::take(&mut forms.items);
        let mut bounds = bounds(&self.t, &forms.rows, items, &forms.lattice, work)?;
        let (lattice, next) = (&mut forms.lattice, self.given + 2 * self.splits.len());
        let (facts, clash) = bounds.facts(lattice, self.t.column(next), work)?;
        facts.into_iter().for_each(|it| self.knows(it));
        forms.bounds = Some(bounds);
        (clash.map(|it| self.t.completed(collected(it), work))).transpose()
    }

    /// The bounds of the narrowest form on the side are rounded, and while that leaves it one value, those of the narrowest in the slice.
    /// The side is then to be looked at again, unless it was refuted.
    fn peeled(
        &mut self,
        side: Option<Side>,
        it: &mut Narrow,
        lattice: &Lattice,
        work: &mut Work,
    ) -> Go<Option<Refutation>> {
        let (from, before) = (self.t.basis.clone(), it.held);
        // (how many forms were held when the others were chosen)
        let mut sliced = if side.is_none() { before } else { usize::MAX };
        'all: while let Some(form) = it.forms.get(it.held).cloned() {
            let (turned, mut width) = (form.iter().map(|(x, k)| (*x, -k)).collect(), Int::ZERO);
            for a in [turned, form] {
                if self.t.raise(&a, work)?.is_some() {
                    break 'all;
                }
                let (broken, above) = (self.t.is_a_fraction(&a, work)?, self.above(a, work)?);
                width = &(&width - &above.c) - &Int::ONE;
                if broken {
                    let denial = self.sides(side, above) + 1;
                    self.t.in_force.push(self.given + denial);
                    let Some(clash) = self.t.settle(work)? else {
                        break 'all;
                    };
                    let mut done = self.closed(Some(denial), clash, work)?;
                    let mut stands = done.is_none() && self.takes_up(side, from.clone(), work)?;
                    if stands && let Some(clash) = self.t.settle(work)? {
                        (done, stands) = (self.closed(side, clash, work)?, false);
                    }
                    if !stands {
                        it.held = before;
                        return Ok(done);
                    }
                }
            }
            if width.is_zero() {
                it.held += 1;
            } else if std::mem::replace(&mut sliced, it.held) != it.held {
                it.slice(&mut self.t, lattice, work)?;
            } else {
                break;
            }
        }
        if side.is_some() {
            it.held = before;
        }
        let (past, due) = (None, false);
        self.open.push(Open {
            side,
            from,
            past,
            due,
        });
        Ok(None)
    }

    /// Back to the whole, with the facts.
    fn anew(&mut self, work: &mut Work) -> Go<Option<Terms>> {
        self.t.in_force = self.facts().map(|it| self.given + it).collect();
        self.t.take_up(self.root.clone(), work)?;
        self.t.settle(work)
    }

    fn is_less(&self, at: (&Basis, Option<usize>), work: &mut Work) -> Go<bool> {
        let less = |best| Ok(order(at, (best, None), work)?.is_lt());
        self.best.as_ref().map_or(Ok(true), less)
    }

    /// Whole numbers along the ray from the point, but for the coordinates that are `set`. It ends if the bounded ones suit.
    fn far(&self, forms: &Forms, set: Terms, work: &mut Work) -> Go<Basis> {
        let (lattice, ray) = (&forms.lattice, &forms.narrow.as_ref().expect("a ray").ray);
        let (mut at, mut slopes) = (Vec::new(), Vec::new());
        for (form, is) in lattice.forms.iter().zip(&lattice.is) {
            let ((n, d), mut slope) = (self.t.value(&Int::ZERO, form, work)?, Int::ZERO);
            for (x, k) in form.iter().filter(|_| *is == Is::Free) {
                let x = (lattice.vars.binary_search(x)).expect("a variable of the lattice");
                slope = &slope + &work.times(k, &ray[x])?;
            }
            work.product(&n, &d)?;
            at.push(n.div_round(&d));
            slopes.push(slope);
        }
        set.into_iter().for_each(|(y, it)| at[y] = it);
        let mut all = vec![Int::ZERO; self.vars];
        (self.t.basis.iter()).for_each(|(x, line)| all[*x] = line.c.div_floor(&line.d));
        loop {
            let sum = |c: &Int, a: &Terms, at: &[Int], work: &mut Work| {
                (a.iter()).try_fold(c.clone(), |sum, (x, k)| Ok(&sum + &work.times(k, &at[*x])?))
            };
            for (&x, (c, a)) in lattice.vars.iter().zip(&lattice.of) {
                all[x] = sum(c, a, &at, work)?;
            }
            let mut holds = lattice.vars.iter().all(|&x| !all[x].is_neg());
            for row in forms.rows.iter().map(|&i| self.t.row(i)) {
                holds = holds && !sum(&row.c, &row.a, &all, work)?.is_neg();
            }
            if holds {
                let all = all.into_iter().enumerate().filter(|it| !it.1.is_zero());
                return Ok(all.map(|(x, c)| (x, Rc::new(Line::whole(c)))).collect());
            }
            for (at, slope) in at.iter_mut().zip(&mut slopes) {
                work.pay(8 + 2 * slope.words() as u64)?;
                (*at, *slope) = (&*at + slope, &*slope + slope);
            }
        }
    }

    /// The variables whose values are fractions.
    fn fractions(&self) -> impl DoubleEndedIterator<Item = usize> {
        let broken = |it: &Line| !it.d.is_one() && !it.c.rem_euclid(&it.d).is_zero();
        (self.t.basis.iter()).filter_map(move |it| broken(&it.1).then_some(it.0))
    }

    /// The variables and the rows that are tied to a variable whose value is a fraction.
    fn tied(&self, work: &mut Work) -> Go<[Vec<usize>; 2]> {
        let mut vars = antt_values::Set::from_iter(self.fractions());
        let (mut todo, mut rows) = (vars.sorted(), vec![false; self.given]);
        while let Some(x) = todo.pop() {
            for i in self.t.naming(x) {
                if !std::mem::replace(&mut rows[i], true) {
                    work.pay(4 * self.t.row(i).a.len() as u64)?;
                    let named = self.t.row(i).a.iter().map(|it| it.0);
                    todo.extend(named.filter(|x| vars.insert(*x)));
                }
            }
        }
        let rows = (0..self.given).filter(|i| rows[*i]);
        Ok([vars.sorted(), rows.collect()])
    }

    fn forms(&mut self, work: &mut Work) -> Go<Forms> {
        let [vars, rows] = self.tied(work)?;
        let (items, rounded, bounds, narrow) = Default::default();
        let lattice = Lattice::new(vars);
        let mut it = Forms {
            lattice,
            rows,
            items,
            rounded,
            bounds,
            narrow,
        };
        for &i in &it.rows {
            if self.t.row(i).eq {
                self.t.takes(i);
                if let Some(form) = it.lattice.solve(&self.t.row(i).c, &self.t.row(i).a, work)? {
                    // (the equations refute both sides of the split on it)
                    it.rounded = vec![(self.t.column(i), [Int::ONE, Int::ZERO], form)];
                    return Ok(it);
                }
            }
        }
        for (&x, (c, a)) in it.lattice.vars.iter().zip(&it.lattice.of) {
            it.items.push((x, c.clone(), a.clone()));
        }
        for &i in it.rows.iter().filter(|&&i| !self.t.row(i).eq) {
            let (c, a) = (it.lattice).by_coordinates(&self.t.row(i).c, &self.t.row(i).a, work)?;
            it.items.push((self.t.column(i), c, a));
        }
        for (column, c, a) in &it.items {
            let g = (a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
            if g > Int::ONE
                && let rest = c.rem_euclid(&g)
                && !rest.is_zero()
            {
                let a = Vec::from_iter(a.iter().map(|(y, k)| (*y, k.div_exact(&g))));
                let form = it.lattice.by_variables(&a, work)?;
                it.rounded.push((*column, [rest, g], form));
            }
        }
        Ok(it)
    }

    /// A form whose value at the point is a fraction.
    fn form(&self, forms: &Forms, first: bool, work: &mut Work) -> Go<Option<On>> {
        work.pay(4 * self.t.basis.len() as u64)?;
        let Some(last) = self.fractions().next_back() else {
            return Ok(None);
        };
        for (column, [rest, g], form) in &forms.rounded {
            let (n, d) = match column.checked_sub(self.vars).map(|i| self.t.row(i)) {
                None => self.t.value(&Int::ZERO, &[(*column, Int::ONE)], work)?,
                Some(row) => self.t.value(&row.c, &row.a, work)?,
            };
            if *n < work.times(rest, &d)? {
                let denial = self.t.column(self.given + 2 * self.splits.len());
                let why = match g.is_zero() {
                    true => vec![(denial, Int::ONE)],
                    false => vec![(*column, Int::ONE), (denial, g.clone())],
                };
                let row = self.above(form.clone(), work)?;
                return Ok(Some(On::Rounds(Fact {
                    row,
                    why,
                    spare: false,
                })));
            }
        }
        let narrow = forms
            .narrow
            .as_ref()
            .filter(|_| first)
            .map_or(&[][..], |it| &it.forms);
        for (j, form) in narrow.iter().enumerate() {
            if self.t.is_a_fraction(form, work)? {
                return self.on(narrow, j, work).map(Some);
            }
        }
        Ok(Some(On::Last(last)))
    }

    /// A split on the narrow form `j`; but if that keeps coming back, the point creeps, and an earlier form is held to its value.
    fn on(&self, narrow: &[Terms], j: usize, work: &mut Work) -> Go<On> {
        let sides = |j| {
            let all = self.t.in_force.iter().map(|it| it - self.given);
            all.filter(move |it| self.splits[it / 2].on == Some(j))
        };
        for k in (0..j).filter(|_| sides(j).count() > 1) {
            work.pay(2 * self.t.in_force.len() as u64)?;
            let mut row = self.above(narrow[k].clone(), work)?;
            for denied in [true, false] {
                let row_of = |it: Side| &self.t.more[it | 1];
                if !sides(k).any(|it| (it % 2 == 0) == denied && row_of(it).c == row.c) {
                    return Ok(On::Narrow(k, row, Some(usize::from(!denied))));
                }
                row.c = &row.c + &Int::ONE;
            }
        }
        Ok(On::Narrow(j, self.above(narrow[j].clone(), work)?, None))
    }

    /// The form is above the whole number below its value.
    fn above(&self, a: Terms, work: &mut Work) -> Go<Constraint> {
        let (n, d) = self.t.value(&Int::ZERO, &a, work)?;
        work.product(&n, &d)?;
        work.pay(8 * (a.len() + self.t.basis.len()) as u64)?;
        let c = &-&n.div_floor(&d) - &Int::ONE;
        Ok(Constraint { c, a, eq: false })
    }

    /// A split whose second side is the row. Its first side.
    fn sides(&mut self, under: Option<Side>, row: Constraint) -> Side {
        let (c, a) = (&-&row.c - &Int::ONE, row.a.iter().map(|(x, k)| (*x, -k)));
        let a = a.collect();
        self.t.more.extend([Constraint { c, a, eq: false }, row]);
        self.splits.push(Split {
            under,
            done: [None; 2],
            idle: false,
            depth: under.map_or(0, |it| self.splits[it / 2].depth + 1),
            holds: None,
            known: Default::default(),
            why: Vec::new(),
            spare: false,
            on: None,
        });
        2 * self.splits.len() - 2
    }

    /// The sides that hold under none, but for those of which another says more.
    fn facts(&self) -> impl Iterator<Item = Side> {
        (self.known.iter().copied()).filter(|it| !self.splits[it / 2].spare)
    }

    /// Its denial is refuted when a proof rests on it.
    fn knows(&mut self, fact: Fact) {
        let first = self.sides(None, fact.row);
        let split = &mut self.splits[first / 2];
        (split.holds, split.why, split.spare) = (Some(None), fact.why, fact.spare);
        self.known.push(first + 1);
    }

    /// `due`: the side that is taken up first, and a variable past which the points of the other are greater. Else both sides are looked
    /// at before either is split, since one may fail at once.
    fn split(&mut self, under: Option<Side>, above: Constraint, due: Option<(usize, usize)>) {
        let (first, basis) = (self.sides(under, above), &self.t.basis);
        let open = |side, past, due| Open {
            side: Some(side),
            from: basis.clone(),
            past,
            due,
        };
        self.open.extend(match due {
            Some((k, x)) => [
                open(first + 1 - k, Some(x), false),
                open(first + k, None, true),
            ],
            None => [first + 1, first].map(|it| open(it, None, false)),
        });
    }

    /// Takes up the open side with the least point, the newest among equals; if `deep`, a side of the newest split.
    fn next(&mut self, deep: bool, work: &mut Work) -> Go<Option<(Option<Side>, bool)>> {
        loop {
            let Some(mut best) = self.open.len().checked_sub(1) else {
                return Ok(None);
            };
            let split = |k: usize| self.open[k].side.map(|it| it / 2);
            let newest = split(best);
            for k in (0..best).rev().take_while(|&k| !deep || split(k) == newest) {
                let [new, old] = [k, best].map(|k| &self.open[k]);
                let order = order((&new.from, new.past), (&old.from, old.past), work)?;
                if order.then(new.due.cmp(&old.due)).is_lt() {
                    best = k;
                }
            }
            let Open {
                side,
                from,
                past,
                due,
            } = self.open.remove(best);
            if !self.is_less((&from, past), work)? {
                return Ok(None);
            }
            if self.takes_up(side, from, work)? {
                return Ok(Some((side, due)));
            }
        }
    }

    /// Unless it has been refuted, or lies under what has.
    fn takes_up(&mut self, side: Option<Side>, from: Basis, work: &mut Work) -> Go<bool> {
        let way = std::iter::successors(side, |it| self.splits[it / 2].under);
        let way = Vec::from_iter(way);
        work.pay(2 * way.len() as u64)?;
        let gone =
            |it: &Side| self.splits[it / 2].idle || self.splits[it / 2].done[it % 2].is_some();
        if way.iter().any(gone) {
            return Ok(false);
        }
        let known = way.iter().flat_map(|it| &self.splits[it / 2].known[it % 2]);
        let open = way.iter().filter(|it| self.splits[*it / 2].holds.is_none());
        let all = open.chain(known).copied().chain(self.facts());
        self.t.in_force = all.map(|it| self.given + it).collect();
        work.pay(self.t.in_force.len() as u64)?;
        self.t.take_up(from, work)?;
        Ok(true)
    }

    /// The side is refuted, and so may be those above it. The refutation, if all is.
    fn closed(
        &mut self,
        mut at: Option<Side>,
        clash: Terms,
        work: &mut Work,
    ) -> Go<Option<Refutation>> {
        let mut proof = self.clash(clash);
        loop {
            let known = at.map_or(&mut self.known, |it| &mut self.splits[it / 2].known[it % 2]);
            for side in std::mem::take(known).into_iter().rev() {
                if self.proofs[proof].rests_on.binary_search(&side).is_ok() {
                    if self.splits[side / 2].done == [None; 2] {
                        let why = std::mem::take(&mut self.splits[side / 2].why);
                        let clash = self.t.completed(collected(why), work)?;
                        self.splits[side / 2].done[1 - side % 2] = Some(self.clash(clash));
                    }
                    proof = self.joined(side, proof, work)?;
                }
            }
            let Some(side) = at else {
                return Ok(Some(self.written(proof)));
            };
            let (split, rests_on) = (&self.splits[side / 2], &self.proofs[proof].rests_on);
            at = split.under;
            if split.holds.is_none() && rests_on.binary_search(&side).is_ok() {
                if split.done[1 - side % 2].is_none() {
                    let above = rests_on.iter().filter(|it| **it != side);
                    let above =
                        above.filter_map(|&it| self.splits[it / 2].holds.unwrap_or(Some(it)));
                    let under = above.max_by_key(|it| self.splits[it / 2].depth);
                    work.pay(2 * rests_on.len() as u64)?;
                    let split = &mut self.splits[side / 2];
                    (split.done[side % 2], split.holds) = (Some(proof), Some(under));
                    let known =
                        under.map_or(&mut self.known, |it| &mut self.splits[it / 2].known[it % 2]);
                    known.push(side ^ 1);
                    return Ok(None);
                }
                proof = self.joined(side, proof, work)?;
            }
            self.splits[side / 2].idle = true;
        }
    }

    fn clash(&mut self, clash: Terms) -> usize {
        let sides = clash.iter().filter_map(|it| it.0.checked_sub(self.given));
        let (rests_on, why) = (sides.collect(), Why::Clash(clash));
        self.proofs.push(Proof {
            why,
            rests_on,
            nests: 0,
        });
        self.proofs.len() - 1
    }

    /// The proof by the split, whose other side is done.
    fn joined(&mut self, side: Side, proof: usize, work: &mut Work) -> Go<usize> {
        self.splits[side / 2].done[side % 2] = Some(proof);
        let [a, b] = (self.splits[side / 2].done).map(|it| &self.proofs[it.expect("a proof")]);
        let mut rests_on = [&a.rests_on[..], &b.rests_on].concat();
        work.pay(2 * rests_on.len() as u64)?;
        rests_on.retain(|it| it / 2 != side / 2);
        rests_on.sort_unstable();
        rests_on.dedup();
        let nests = a.nests.max(b.nests) + u32::from(a.nests == b.nests);
        let why = Why::Split(side / 2);
        self.proofs.push(Proof {
            why,
            rests_on,
            nests,
        });
        Ok(self.proofs.len() - 1)
    }

    /// Of each split the side whose proof nests less is the denial.
    fn written(&mut self, proof: usize) -> Refutation {
        let given = self.given;
        let (mut blocks, mut number) = (vec![Block::default()], vec![0; self.splits.len()]);
        let mut todo = vec![(proof, 0, given)];
        while let Some((proof, block, next)) = todo.pop() {
            match &mut self.proofs[proof].why {
                Why::Clash(all) => {
                    let sides = all.iter_mut().filter(|it| it.0 >= given);
                    sides.for_each(|it| it.0 = number[(it.0 - given) / 2]);
                    blocks[block].clash = std::mem::take(all);
                }
                &mut Why::Split(split) => {
                    let [a, b] = self.splits[split].done.map(|it| it.expect("a proof"));
                    let claimed = usize::from(self.proofs[a].nests <= self.proofs[b].nests);
                    let (claim, inner) = (self.t.more[2 * split + claimed].clone(), blocks.len());
                    blocks[block].claims.push((claim, inner));
                    blocks.push(Block::default());
                    number[split] = next;
                    todo.push(([a, b][claimed], block, next + 1));
                    todo.push(([a, b][1 - claimed], inner, next + 1));
                }
            }
        }
        Refutation { given, blocks }
    }
}
