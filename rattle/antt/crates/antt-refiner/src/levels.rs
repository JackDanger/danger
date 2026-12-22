// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Equations between levels (s5 §5.5).

use crate::unify::Compared;
use crate::wait::{Mark, On, Stage};
use crate::{Cx, El, Res};
use antt_tree::Place;
use antt_tree::finding::parts::Solvers;
use antt_tree::finding::{LevelOrigin, LevelTooLarge, TypeMismatch};
use antt_values::{BlankId, FIRST_BLANK, Level, MAX_WRITTEN, News};

#[derive(Default)]
pub struct State {
    /// a written level with a blank in it, what it must be at least, and its place
    written: Vec<(Level, Option<Level>, Place)>,
    /// a blank that stands only in its join with this bound
    bounds: Vec<(u32, Level)>,
    /// of each copy of a case, the one around it; the blanks that a copy has left open
    copies: Vec<u32>,
    of_a_copy: Vec<(u32, u32)>,
    /// what stands for levels that are left out, from the first copy on
    left_out: Vec<Level>,
}

impl State {
    pub fn mark(&self) -> [usize; 4] {
        let (of_a_copy, left_out) = (self.of_a_copy.len(), self.left_out.len());
        [self.written.len(), self.bounds.len(), of_a_copy, left_out]
    }

    pub fn back_to(&mut self, [written, bounds, of_a_copy, left_out]: [usize; 4]) {
        self.of_a_copy.truncate(of_a_copy);
        self.left_out.truncate(left_out);
        self.written.truncate(written);
        self.bounds.truncate(bounds);
    }
}

/// The summands of a level, whose parameters ascend. The number is one only if it lies above every offset.
#[derive(Clone, PartialEq, Default)]
struct Sum {
    number: Option<u64>,
    atoms: Vec<(u32, u64)>,
}

impl Sum {
    /// Its value where all parameters are 0.
    fn least(&self) -> u64 {
        (self.atoms.iter()).fold(self.number.unwrap_or(0), |n, x| n.max(x.1))
    }

    fn open(&self) -> impl Iterator<Item = (u32, u64)> {
        self.atoms.iter().copied().filter(|x| x.0 >= FIRST_BLANK)
    }

    fn offset(&self, p: u32) -> Option<u64> {
        let at = self.atoms.binary_search_by_key(&p, |x| x.0);
        at.ok().map(|at| self.atoms[at].1)
    }

    /// Drops what lies strictly below the other side at every valuation.
    fn drop_below(&mut self, other: &Sum) -> bool {
        let before = (self.number, self.atoms.len());
        self.number = self.number.filter(|&n| n >= other.least());
        (self.atoms).retain(|x| other.offset(x.0).is_none_or(|j| j <= x.1));
        before != (self.number, self.atoms.len())
    }

    /// Without what `bound + k` covers.
    fn drop_under(&mut self, bound: &Sum, k: u64) {
        self.number = self.number.filter(|&n| n > bound.least() + k);
        (self.atoms).retain(|x| bound.offset(x.0).is_none_or(|j| j + k < x.1));
    }

    fn covers(&self, other: &Sum) -> bool {
        let mut left = other.clone();
        left.drop_under(self, 0);
        left == Sum::default()
    }

    /// Less `n`, if each summand is so much at least.
    fn less(&self, n: u64) -> Option<Sum> {
        let low = self.number.is_some_and(|c| c < n) || self.atoms.iter().any(|x| x.1 < n);
        (!low).then(|| Sum {
            number: self.number.map(|c| c - n),
            atoms: self.atoms.iter().map(|x| (x.0, x.1 - n)).collect(),
        })
    }

    fn single(&self) -> Option<(u32, u64)> {
        match self.atoms[..] {
            [x] if self.number.is_none() => Some(x),
            _ => None,
        }
    }
}

enum Step {
    Holds,
    Fails,
    Waits,
    Solve(u32, Sum),
    /// the join of this with a new blank
    Raise(u32, Sum),
}

/// `side ≡ rigid`, where `blank + k` is the one open summand of `side`, beside others.
fn beside_rigid(side: &Sum, (blank, k): (u32, u64), rigid: &Sum) -> Step {
    let own = |x: &(u32, u64)| side.offset(x.0) == Some(x.1);
    let beside = side.atoms.iter().filter(|x| x.0 != blank);
    let (top, least) = (
        rigid.least(),
        beside
            .clone()
            .fold(side.number.unwrap_or(0), |n, x| n.max(x.1)),
    );
    let wanted = Vec::from_iter(rigid.atoms.iter().filter(|x| !own(x)));
    if beside.clone().any(|x| rigid.offset(x.0) != Some(x.1))
        || least > top
        || top < k
        || wanted.iter().any(|x| x.1 < k)
    {
        return Step::Fails;
    }
    let atoms = Vec::from_iter(wanted.iter().map(|x| (x.0, x.1 - k)));
    let theirs = atoms.iter().fold(0, |n, x| n.max(x.1));
    if beside.clone().any(|x| x.1 >= k) || least == top && theirs < top - k {
        return Step::Waits;
    }
    let number = Some(top - k);
    Step::Solve(blank, Sum { number, atoms })
}

/// A parameter that no declaration has.
pub const UNMADE: u32 = FIRST_BLANK - 1;
/// A blank that is not made, and would be the youngest.
const SOUGHT: u32 = u32::MAX;

impl El<'_, '_> {
    fn sum(&mut self, l: Level) -> Sum {
        let l = self.m.solved_level(l);
        let atoms = Vec::from_iter(self.m.terms.level_pairs(l));
        let n = self.m.terms.level_constant(l);
        let number = (atoms.is_empty() || atoms.iter().all(|x| x.1 < n)).then_some(n);
        Sum { number, atoms }
    }

    /// If the level was solved by another open level, with no bound and outside copies: the two.
    pub fn only_renames(&mut self, news: News) -> Option<[On; 2]> {
        let News::Level(old) = news else { return None };
        let own = self.m.level_param(old);
        let new = (self.sum(own).single()).filter(|it| it.0 >= FIRST_BLANK && it.1 == 0)?;
        let bound = self.bound(old).or(self.bound(new.0));
        (bound.is_none() && self.levels.copies.is_empty()).then_some([old, new.0].map(On::Level))
    }

    fn bound(&mut self, p: u32) -> Option<Sum> {
        let bound = self.levels.bounds.iter().find(|it| it.0 == p)?.1;
        Some(self.sum(bound))
    }

    /// The text beneath is one copy of a case.
    pub fn one_copy(&mut self, cx: Cx) -> Cx {
        self.levels.copies.push(self.ambient(cx).copied);
        let copy = self.levels.copies.len() as u32;
        self.with_ambient(cx, |it| it.copied = copy)
    }

    /// From now on only what is compared in the copy around decides the levels that its text has left out since so many were made,
    /// since later text could give each copy another.
    pub fn stay_in_their_copy(&mut self, cx: Cx, since: u32) {
        for p in FIRST_BLANK + since..FIRST_BLANK + self.mark().levels {
            let own = self.m.level_param(p);
            if !self.sketch && self.sum(own).open().next().is_some() {
                self.levels.of_a_copy.push((p, self.ambient(cx).copied));
                if self.is_left_out(p) {
                    self.levels.left_out.push(own);
                }
            }
        }
    }

    /// A level that is left out was found to be `l`, with no blank made for it.
    pub fn left_out_as(&mut self, l: Level) {
        if !self.levels.copies.is_empty() && self.m.terms.has_blank(l) && !self.sketch {
            self.levels.left_out.push(l);
        }
    }

    fn is_left_out(&self, p: u32) -> bool {
        use LevelOrigin::{Argument, StatedByCon, Written};
        matches!(
            self.level_origin(p).1,
            Argument { .. } | StatedByCon { .. } | Written
        )
    }

    /// A universe stays in its copy only if a level that is left out has been solved by it.
    fn is_in_its_copy(&mut self, p: u32) -> bool {
        let around = |its: u32| {
            let out = |&it: &u32| Some(self.levels.copies[it.checked_sub(1)? as usize]);
            let here = self.compared_in().map(|cx| self.ambient(cx).copied);
            here.is_none() || std::iter::successors(here, out).any(|it| it == its)
        };
        let inside = match self.level_origin(p).1 {
            // (a part of a blank belongs where the blank does)
            LevelOrigin::UniverseOf(b) => around(self.ambient(self.origin(BlankId(b.0)).cx).copied),
            _ => (self.levels.of_a_copy.iter()).all(|&(q, its)| q != p || around(its)),
        };
        if inside || self.is_left_out(p) {
            return inside;
        }
        let left_out = self.levels.left_out.len();
        self.m.meter.walk(left_out as u64);
        (0..left_out).all(|k| self.sum(self.levels.left_out[k]).offset(p).is_none())
    }

    fn step(&mut self, mut a: Sum, mut b: Sum) -> Step {
        // a blank whose bound is known is the whole join
        for side in [&mut a, &mut b] {
            for (p, k) in Vec::from_iter(side.open()) {
                if let Some(bound) = self.bound(p).filter(|it| it.open().next().is_none()) {
                    side.drop_under(&bound, k);
                }
            }
        }
        while a.drop_below(&b) | b.drop_below(&a) {}
        let empty = |s: &Sum| s.number.is_none() && s.atoms.is_empty();
        if a == b {
            return Step::Holds;
        }
        if empty(&a) || empty(&b) || a.open().chain(b.open()).next().is_none() {
            return Step::Fails;
        }
        let mut kept = Vec::new();
        if !self.levels.copies.is_empty() {
            kept.extend(a.open().chain(b.open()).map(|x| x.0));
            kept.retain(|&p| p != SOUGHT && !self.m.level_is_frozen(p) && !self.is_in_its_copy(p));
        }
        let free = |el: &Self, (p, _): (u32, u64)| {
            p == SOUGHT || p >= FIRST_BLANK && !el.m.level_is_frozen(p) && !kept.contains(&p)
        };
        let atom = |el: &Self, s: &Sum| s.single().filter(|&x| free(el, x));
        if let (Some(x), y) = (atom(self, &b), atom(self, &a))
            && y.is_none_or(|y| {
                let [under_x, under_y] = [x, y].map(|it| self.bound(it.0).unwrap_or_default());
                (x.1, !under_y.covers(&under_x), y.0) < (y.1, !under_x.covers(&under_y), x.0)
            })
        {
            std::mem::swap(&mut a, &mut b);
        }
        if let Some((p, n)) = atom(self, &a) {
            let itself = b.atoms.contains(&(p, n));
            b.atoms.retain(|x| x.0 != p);
            let (open, late) = (b.open().next().is_some(), self.stage() > Stage::Walk);
            return match b.less(n) {
                // (what is read later may say it outright)
                Some(rest) if itself && !open && (late || self.bound(p).is_some()) => {
                    Step::Raise(p, rest)
                }
                _ if itself || open && b.single().is_none() => Step::Waits,
                Some(rest) => Step::Solve(p, rest),
                None if open => Step::Waits,
                None => Step::Fails,
            };
        }
        if a.open().next().is_none() {
            std::mem::swap(&mut a, &mut b);
        }
        if b.open().next().is_some() {
            return Step::Waits;
        }
        let (open, zero) = (Vec::from_iter(a.open()), Some(0));
        for &x in &open {
            if let Some(bound) = self
                .bound(x.0)
                .filter(|it| b.less(x.1).as_ref() == Some(it))
                && free(self, x)
            {
                return Step::Solve(x.0, bound);
            }
        }
        match (&open[..], b.number.filter(|_| b.atoms.is_empty())) {
            (&[x], _) if free(self, x) => beside_rigid(&a, x, &b),
            (several, Some(c)) => match several.iter().find(|&&x| x.1 == c && free(self, x)) {
                Some(x) => Step::Solve(
                    x.0,
                    Sum {
                        number: zero,
                        atoms: Vec::new(),
                    },
                ),
                None => Step::Waits,
            },
            _ => Step::Waits,
        }
    }

    /// `a ≡ b`: solves what is forced, and parks the equation if it must wait. It guards no term.
    pub fn levels_equal(&mut self, a: Level, b: Level) -> Compared {
        let mut open = false;
        loop {
            if a == b {
                return Compared::Held;
            }
            let (x, y) = (self.sum(a), self.sum(b));
            let on = Vec::from_iter(x.open().chain(y.open()).map(|x| On::Level(x.0)));
            open |= !on.is_empty();
            match self.step(x, y) {
                Step::Holds => return Compared::Held,
                Step::Fails => {
                    let (one, other) = (self.show_level(a), self.show_level(b));
                    // (two levels that are written out differ as any two terms do)
                    let why = open.then(|| Box::new(Solvers::Levels { one, other }));
                    return Compared::Differs(why);
                }
                Step::Waits => {
                    self.park_levels(a, b, &on);
                    return Compared::Waits;
                }
                Step::Solve(p, by) => {
                    // (what is to equal a blank with a bound gets the join)
                    let by = self.m.level(by.number.unwrap_or(0), by.atoms);
                    let by = self.at_least(by, false);
                    self.m.solve_level(p, by);
                }
                Step::Raise(p, mut rest) => {
                    let old = self.bound(p).unwrap_or_default();
                    rest.number = rest.number.max(old.number);
                    rest.atoms.extend(old.atoms);
                    let bound = self.m.level(rest.least(), rest.atoms.clone());
                    let (at, origin) = self.level_origin(p);
                    let new = self.level_blank(at, origin);
                    rest.atoms.extend(self.sum(new).atoms);
                    let new = rest.atoms[rest.atoms.len() - 1].0;
                    self.inherit_age(On::Level(new), On::Level(p));
                    let copy = self.levels.of_a_copy.iter().find(|it| it.0 == p).copied();
                    self.levels.of_a_copy.extend(copy.map(|it| (new, it.1)));
                    self.bound_level(new, bound);
                    let by = self.m.level(rest.least(), rest.atoms);
                    self.m.solve_level(p, by);
                }
            }
        }
    }

    /// What `a ≡ b` forces for the unknown that `a` names as the parameter `UNMADE`, joined with its bound.
    pub fn forced_level(&mut self, a: Level, bound: Option<Level>, b: Level) -> Option<Level> {
        let (mut x, y, new) = (self.sum(a), self.sum(b), SOUGHT);
        x.atoms
            .iter_mut()
            .filter(|it| it.0 == UNMADE)
            .for_each(|it| it.0 = new);
        x.atoms.sort_unstable();
        self.levels.bounds.extend(bound.map(|l| (new, l)));
        let step = self.step(x, y);
        self.levels.bounds.pop_if(|it| it.0 == new);
        let Step::Solve(SOUGHT, by) = step else {
            return None;
        };
        let by = self.m.level(by.number.unwrap_or(0), by.atoms);
        let by = self.at_least(by, false);
        Some(bound.map_or(by, |l| self.m.level_max(l, by)))
    }

    /// The level is held to the kernel's bound, and to `least`, when it is known; `least` solves nothing.
    pub fn hold_written_level(&mut self, l: Level, least: Option<Level>, at: Place) {
        self.levels.written.push((l, least, at));
    }

    /// The blank `p` stands only in its join with this bound.
    pub fn bound_level(&mut self, p: u32, bound: Level) {
        self.levels.bounds.push((p, bound));
    }

    /// The level with the bounds of its blanks written out, for a reader who does not know them.
    pub fn with_bounds(&mut self, l: Level) -> Level {
        self.at_least(l, true)
    }

    /// `written`: the least of a written level counts as a bound of its blank.
    fn at_least(&mut self, l: Level, written: bool) -> Level {
        let (mut all, mut done) = (self.m.solved_level(l), Vec::new());
        // (a blank rises once for each bound at most, unless the bounds go round)
        let most = self.levels.bounds.len();
        let new = |x: &(u32, u64), done: &[(u32, u64)]| {
            x.0 >= FIRST_BLANK
                && !done.contains(x)
                && done.iter().filter(|it| it.0 == x.0).count() <= most
        };
        while let Some((p, k)) = (self.m.terms.level_pairs(all))
            .filter(|x| new(x, &done))
            .max()
        {
            done.push((p, k));
            let read = if written {
                self.levels.written.len()
            } else {
                0
            };
            (self.m.meter).walk(1 + (read + (done.len() + most) / 16) as u64);
            let bounds = self.levels.bounds.iter().filter(|it| it.0 == p);
            let mut bounds = Vec::from_iter(bounds.map(|it| (it.1, 0)));
            if written {
                bounds.extend(self.written_over(p));
            }
            for (bound, of) in bounds {
                let (bound, moved) = (self.m.solved_level(bound), |n: u64| {
                    (n + k).saturating_sub(of)
                });
                let pairs = self.m.terms.level_pairs(bound).map(|(q, j)| (q, moved(j)));
                let n = moved(self.m.terms.level_constant(bound));
                let raised = self.m.level(n, pairs.collect());
                all = self.m.level_max(all, raised);
            }
        }
        all
    }

    /// For each written level that is the blank `p` at an offset: its least, and the offset.
    fn written_over(&mut self, p: u32) -> Vec<(Level, u64)> {
        let mut all = Vec::new();
        for (l, least, _) in self.levels.written.clone() {
            let l = self.m.solved_level(l);
            let atom = self.m.terms.atom(l).filter(|it| it.0 == p);
            all.extend(least.zip(atom.map(|it| it.1.into())));
        }
        all
    }

    /// The blank stands for a level that is written as a join with something known.
    pub fn is_written_above(&mut self, p: u32) -> bool {
        let terms = self.m.terms;
        (self.written_over(p).iter())
            .any(|&(least, k)| terms.level_scope(least) > 0 || terms.level_constant(least) > k)
    }

    /// The least that the blank can be, as far as that names no blank.
    pub fn least_level(&mut self, p: u32) -> Level {
        let own = self.m.level_param(p);
        let l = self.with_bounds(own);
        let pairs = self.m.terms.level_pairs(l).filter(|it| it.0 < FIRST_BLANK);
        (self.m).level(self.m.terms.level_constant(l), pairs.collect())
    }

    /// What a horizon asks of the levels that are known.
    pub fn levels_hold(&mut self, mark: Mark) -> Res {
        use LevelOrigin::{OfAForm, UniverseOf};
        let blanks = FIRST_BLANK + mark.levels..FIRST_BLANK + self.mark().levels;
        let mut all = self.levels.written.clone();
        // (the universe of a type is in no term)
        let written = |p| !matches!(self.level_origin(p).1, UniverseOf(_) | OfAForm(_));
        let blanks = Vec::from_iter(blanks.filter(|&p| written(p)));
        let each = |p| (self.m.level_param(p), None, self.level_origin(p).0);
        all.extend(blanks.into_iter().map(each));
        for (l, least, at) in all {
            let l = self.m.solved_level(l);
            if let Some(least) = least.map(|it| self.m.solved_level(it))
                && !self.m.terms.has_blank(l)
                && !self.m.terms.fits_in(least, l)
            {
                let (at_least, needed) = (self.show_level(least), self.show_level(l));
                let low = TypeMismatch::WrittenLevelAboveWhatIsNeeded { at_least, needed };
                return Err(low.at(at));
            }
            let (least, most) = (self.m.terms.level_constant(l), MAX_WRITTEN);
            if least > most {
                return Err(LevelTooLarge::InferredBeyondTheBound { least, most }.at(at));
            }
        }
        Ok(())
    }
}
