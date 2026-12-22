// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Coordinates for the whole numbers at which the equations hold: forms in the variables on which a search can branch.

use super::tableau::{Go, Terms, Work, at, collected};
use crate::int::Int;

#[derive(Clone, Copy, PartialEq)]
pub enum Is {
    Free,
    /// by an equation
    Fixed,
    /// it takes finitely many values
    Bounded,
    /// it takes one
    Known,
}

/// A change of variables that whole numbers survive in both directions. Variables and coordinates are both numbered by places in `vars`.
pub struct Lattice {
    pub vars: Vec<usize>,
    /// each variable, by the coordinates that are not fixed
    pub of: Vec<(Int, Terms)>,
    /// each coordinate that is not fixed, by the variables
    pub forms: Vec<Terms>,
    pub is: Vec<Is>,
}

impl Lattice {
    /// `vars` is sorted.
    pub fn new(vars: Vec<usize>) -> Lattice {
        let unit = |k| vec![(k, Int::ONE)];
        Lattice {
            of: (0..vars.len()).map(|k| (Int::ZERO, unit(k))).collect(),
            forms: vars.iter().map(|&x| unit(x)).collect(),
            is: vec![Is::Free; vars.len()],
            vars,
        }
    }

    /// `c + Σ k·x` by the coordinates.
    pub fn by_coordinates(&self, c: &Int, a: &[(usize, Int)], work: &mut Work) -> Go<(Int, Terms)> {
        let (mut c, mut all) = (c.clone(), Vec::new());
        for (x, k) in a {
            let (its, terms) = &self.of[self
                .vars
                .binary_search(x)
                .expect("a variable of the lattice")];
            c = &c + &work.times(k, its)?;
            for (y, times) in terms {
                all.push((*y, work.times(k, times)?));
            }
        }
        Ok((c, collected(all)))
    }

    /// `Σ k·y` by the variables.
    pub fn by_variables(&self, a: &[(usize, Int)], work: &mut Work) -> Go<Terms> {
        let mut all = Vec::new();
        for (y, k) in a {
            for (x, times) in &self.forms[*y] {
                all.push((*x, work.times(k, times)?));
            }
        }
        Ok(collected(all))
    }

    /// The coordinate `p` becomes `p + Σ q·y`.
    pub fn shear(&mut self, p: usize, q: &[(usize, Int)], work: &mut Work) -> Go {
        let more = self.by_variables(q, work)?;
        self.forms[p] = work.mixed((&Int::ONE, &self.forms[p]), (&Int::ONE, &more), usize::MAX)?;
        work.pay(2 * self.of.len() as u64)?;
        for (_, terms) in &mut self.of {
            if let Some(k) = at(terms, p) {
                *terms = work.mixed((&Int::ONE, terms), (&-k, q), usize::MAX)?;
            }
        }
        Ok(())
    }

    /// Changes the free coordinates, by Euclid's steps, until the form names one of them at most: that one, with its coefficient `k`,
    /// which is above 0. All others are above `-k / 2` and at most `k / 2`.
    pub fn isolate(&mut self, mut a: Terms, work: &mut Work) -> Go<Option<(usize, Int)>> {
        loop {
            // (among the least, the one with the shortest form)
            let size = |it: &&(usize, Int)| (it.1.abs(), self.forms[it.0].len(), usize::MAX - it.0);
            let free = a.iter().filter(|it| self.is[it.0] == Is::Free);
            let (last, Some((p, k))) = (free.clone().count() == 1, free.min_by_key(size).cloned())
            else {
                return Ok(None);
            };
            let mut q = Vec::new();
            for (y, its) in a.iter_mut().filter(|it| it.0 != p) {
                if last || self.is[*y] == Is::Free {
                    work.product(its, &k)?;
                    work.product(its, &k)?;
                    let times = -(-&*its).div_round(&k.abs());
                    *its = &*its - &(&times * &k.abs());
                    q.push((*y, if k.is_neg() { -times } else { times }));
                }
            }
            q.retain(|it| !it.1.is_zero());
            a.retain(|it| !it.1.is_zero());
            if !q.is_empty() {
                self.shear(p, &q, work)?;
            }
            if last {
                let of = self
                    .of
                    .iter_mut()
                    .flat_map(|it| &mut it.1)
                    .filter(|it| it.0 == p);
                for it in of.chain(&mut self.forms[p]).filter(|_| k.is_neg()) {
                    it.1 = -&it.1;
                }
                return Ok(Some((p, k.abs())));
            }
        }
    }

    /// Takes the equation in. If no whole numbers satisfy it beside those before: a form whose value it makes a fraction.
    pub fn solve(&mut self, c: &Int, a: &[(usize, Int)], work: &mut Work) -> Go<Option<Terms>> {
        let (c, mut a) = self.by_coordinates(c, a, work)?;
        let g = (a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        if g.is_zero() {
            return Ok(None);
        }
        (a.iter_mut()).for_each(|it| it.1 = it.1.div_exact(&g));
        work.product(&c, &g)?;
        if !c.rem_euclid(&g).is_zero() {
            return self.by_variables(&a, work).map(Some);
        }
        let (p, unit) = self.isolate(a, work)?.expect("a free coordinate");
        let value = &-&c.div_exact(&g) * &unit;
        (self.is[p], self.forms[p]) = (Is::Fixed, Vec::new());
        work.pay(2 * self.of.len() as u64)?;
        for (c, terms) in &mut self.of {
            if let Ok(j) = terms.binary_search_by_key(&p, |it| it.0) {
                *c = &*c + &work.times(&terms.remove(j).1, &value)?;
            }
        }
        Ok(None)
    }
}
