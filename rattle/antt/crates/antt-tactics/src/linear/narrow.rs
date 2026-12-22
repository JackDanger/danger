// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms that take finitely many values where the rows hold, the narrowest first, and a direction in which all else grows.
//!
//! If those forms are whole at a point, whole numbers lie far enough along that direction. So a search that branches on them alone ends.
//! That the basis is reduced by the widths of the rows follows Aardal, Hurkens and Lenstra, and Krishnamoorthy and Pataki.

use super::Constraint;
use super::lattice::{Is, Lattice};
use super::reduce::reduce;
use super::tableau::{Basis, Go, Tableau, Terms, Work, at};
use crate::int::Int;
use std::collections::BTreeMap;

/// How often the upper bound of a variable is lowered.
const LOWERED: u8 = 3;

/// The bounds of a form in the coordinates whose coefficients have no common divisor.
#[derive(Default)]
struct Band {
    lo: Option<Int>,
    hi: Option<Int>,
    /// an item on it
    of: usize,
    /// a bound follows from other bands alone
    follows: bool,
}

/// An inequality or a variable: its value is `c + g·form` for the form of its band; `g` is 0 if it has none.
struct Item {
    row: Constraint,
    /// in the tableau
    column: usize,
    c: Int,
    g: Int,
    band: usize,
}

pub struct Bounds {
    items: Vec<Item>,
    bands: Vec<Band>,
    /// the coordinates that were made for bands, in that order
    bounded: Vec<usize>,
}

/// A bound on a coordinate, with the columns and factors that refute its denial.
pub struct Fact {
    pub row: Constraint,
    pub why: Terms,
    /// a later one says more
    pub spare: bool,
}

impl Bounds {
    /// The item's value is at least 0, or if `top` is given at most that.
    fn bound(&mut self, item: usize, top: Option<&Int>, work: &mut Work) -> Go {
        let Item { c, g, band, .. } = &self.items[item];
        if g.is_zero() {
            return Ok(());
        }
        let (n, band) = (top.unwrap_or(&Int::ZERO) - c, &mut self.bands[*band]);
        work.product(&n, g)?;
        if g.is_pos() == top.is_some() {
            let it = n.div_floor(g);
            band.hi = Some(
                band.hi
                    .take()
                    .map_or_else(|| it.clone(), |had| had.min(it.clone())),
            );
        } else {
            let it = n.div_ceil(g);
            band.lo = Some(
                band.lo
                    .take()
                    .map_or_else(|| it.clone(), |had| had.max(it.clone())),
            );
        }
        Ok(())
    }

    /// The greatest or the least value that is known.
    fn end(&self, item: usize, top: bool, work: &mut Work) -> Go<Option<Int>> {
        let Item { c, g, band, .. } = &self.items[item];
        if g.is_zero() {
            return Ok(Some(c.clone()));
        }
        let band = &self.bands[*band];
        let end = if g.is_pos() == top {
            &band.hi
        } else {
            &band.lo
        };
        end.as_ref()
            .map(|it| Ok(c + &work.times(g, it)?))
            .transpose()
    }

    fn is_bounded(&self, item: usize) -> bool {
        let Item { g, band, .. } = &self.items[item];
        g.is_zero() || self.bands[*band].lo.is_some() && self.bands[*band].hi.is_some()
    }

    /// The greatest value of `sign·row` by the bounds of its variables, whose items are `of`; terms without a bound are left out and counted.
    fn greatest(
        &self,
        row: &Constraint,
        sign: &Int,
        of: &dyn Fn(usize) -> usize,
        work: &mut Work,
    ) -> Go<(Int, usize)> {
        let (mut sum, mut open) = (sign * &row.c, 0);
        for (x, k) in &row.a {
            let k = sign * k;
            match self.end(of(*x), k.is_pos(), work)? {
                Some(end) => sum = &sum + &work.times(&k, &end)?,
                None => open += 1,
            }
        }
        Ok((sum, open))
    }
}

pub struct Narrow {
    pub forms: Vec<Terms>,
    /// by the places of the lattice's variables
    pub ray: Vec<Int>,
    /// the forms of the bands with their widths; what the vectors of a basis add to them, and last to the bounded coordinates; and the coordinates for that basis, by the lattice's
    bands: Vec<Terms>,
    widths: Vec<Int>,
    basis: Vec<Vec<Int>>,
    by: Vec<Vec<Int>>,
    bounded: Vec<usize>,
    /// of each band: no item bounds it on one side
    follows: Vec<bool>,
    /// how many of the first forms have one value left
    pub held: usize,
}

impl Narrow {
    /// The forms that are not held are chosen anew for the slice that is left, as by Lenstra.
    pub fn slice(&mut self, t: &mut Tableau, lattice: &Lattice, work: &mut Work) -> Go {
        for (j, a) in (self.bands.iter().enumerate()).filter(|it| self.follows[it.0]) {
            self.widths[j] = width(t, a, &mut Vec::new(), work)?;
        }
        self.reduce(lattice, work)
    }

    fn reduce(&mut self, lattice: &Lattice, work: &mut Work) -> Go {
        let free = self.basis.len() - self.held;
        reduce(
            &mut self.basis[..free],
            &mut self.by[..free],
            &self.widths,
            work.left / 2,
            work,
        )?;
        self.forms.clear();
        for by in self.by.iter().rev() {
            let by =
                (self.bounded.iter().copied().zip(by.iter().cloned())).filter(|it| !it.1.is_zero());
            self.forms
                .push(lattice.by_variables(&Vec::from_iter(by), work)?);
        }
        Ok(())
    }

    /// The same again, by the widths that the bands and the forms so far really have where the rows of `t` hold. Also values of the
    /// bounded coordinates near the middle of that region, rounded off as by Babai: if it is wide in all directions, it holds them.
    pub fn sharpen(&mut self, t: &mut Tableau, lattice: &Lattice, work: &mut Work) -> Go<Terms> {
        let (mut corners, bands, m) = (vec![t.basis.clone()], self.bands.len(), self.forms.len());
        self.widths.resize(bands + m, Int::ZERO);
        for (j, a) in (self.bands.iter().chain(self.forms.iter().rev())).enumerate() {
            self.widths[j] = width(t, a, &mut corners, work)?;
        }
        for (k, it) in self.basis.iter_mut().enumerate() {
            let own = (0..m).map(|j| Int::from(i128::from(j == k)));
            it.splice(bands..it.len() - m, own);
        }
        self.reduce(lattice, work)?;
        let (mut sums, many) = (vec![Int::ZERO; m], Int::from(8 * corners.len() as i128));
        for corner in corners.into_iter().rev() {
            t.take_up(corner, work)?;
            for (sum, form) in sums.iter_mut().zip(self.forms.iter().rev()) {
                let (n, d) = t.value(&Int::ZERO, form, work)?;
                *sum = &*sum + &work.times(&Int::from(8), &n)?.div_floor(&d);
            }
        }
        let mut middle = Vec::from_iter(self.bounded.iter().map(|&y| (y, Int::ZERO)));
        for (sum, it) in sums.iter().zip(&self.basis) {
            for (y, k) in middle.iter_mut().zip(&it[bands + m..]) {
                y.1 = &y.1 + &work.times(k, &sum.div_round(&many))?;
            }
        }
        Ok(middle)
    }
}

/// Twice the width of the form's values where the rows of `t` hold, and one; with the corners at which it is greatest and least.
fn width(t: &mut Tableau, a: &Terms, corners: &mut Vec<Basis>, work: &mut Work) -> Go<Int> {
    t.raise(a, work)?;
    corners.push(t.basis.clone());
    let (hi, d) = t.value(&Int::ZERO, a, work)?;
    let hi = hi.div_ceil(&d);
    t.raise(&Vec::from_iter(a.iter().map(|(x, k)| (*x, -k))), work)?;
    corners.push(t.basis.clone());
    let (lo, e) = t.value(&Int::ZERO, a, work)?;
    let width = &hi - &lo.div_floor(&e);
    Ok(&(&width + &width) + &Int::ONE)
}

/// `rows`: the places of the rows of `t` that name the lattice's variables. `all`: the items' columns and values.
pub fn bounds(
    t: &Tableau,
    rows: &[usize],
    all: Vec<(usize, Int, Terms)>,
    lattice: &Lattice,
    work: &mut Work,
) -> Go<Bounds> {
    let (items, bands, bounded) = Default::default();
    let mut b = Bounds {
        items,
        bands,
        bounded,
    };
    let mut known = BTreeMap::new();
    for (column, c, mut a) in all {
        let row = match column.checked_sub(t.column(0)) {
            Some(i) => t.row(i).clone(),
            None => Constraint {
                c: Int::ZERO,
                a: vec![(column, Int::ONE)],
                eq: false,
            },
        };
        let mut g = (a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        if a.first().is_some_and(|it| it.1.is_neg()) {
            g = -g;
        }
        (a.iter_mut()).for_each(|it| it.1 = it.1.div_exact(&g));
        work.pay(16 * a.len() as u64)?;
        let band = *known.entry(a).or_insert(b.bands.len());
        if band == b.bands.len() {
            b.bands.push(Band {
                of: b.items.len(),
                ..Band::default()
            });
        }
        b.items.push(Item {
            row,
            column,
            c,
            g,
            band,
        });
        b.bound(b.items.len() - 1, None, work)?;
    }
    (b.bands.iter_mut()).for_each(|it| it.follows = it.lo.is_none() || it.hi.is_none());
    let vars = &lattice.vars;
    let of = |x: usize| vars.binary_search(&x).expect("a variable of the lattice");
    // upper bounds of variables, from rows in which all else is bounded
    let (mut todo, mut lowered) = (
        Vec::from_iter(rows.iter().rev().copied()),
        vec![0; vars.len()],
    );
    while let Some(i) = todo.pop() {
        let row = t.row(i);
        for sign in [Int::ONE, Int::from(-1)]
            .iter()
            .take(1 + usize::from(row.eq))
        {
            let (most, 0) = b.greatest(row, sign, &of, work)? else {
                continue;
            };
            for (x, k) in row.a.iter().filter(|it| it.1.is_neg() == sign.is_pos()) {
                let least = b
                    .end(of(*x), false, work)?
                    .expect("a variable is at least 0");
                work.product(&most, k)?;
                let top = &least + &most.div_ceil(&k.abs());
                let had = b.end(of(*x), true, work)?;
                if had.is_none_or(|had| top < had) && lowered[of(*x)] < LOWERED {
                    lowered[of(*x)] += 1;
                    b.bound(of(*x), Some(&top), work)?;
                    todo.extend(t.naming(*x).filter(|it| *it != i));
                }
            }
        }
    }
    for item in vars.len()..b.items.len() {
        if let (most, 0) = b.greatest(&b.items[item].row, &Int::ONE, &of, work)? {
            b.bound(item, Some(&most), work)?;
        }
    }
    Ok(b)
}

impl Bounds {
    /// The bounded bands, those that items bound first, and the narrowest first, each with a row and the width of its values. Each gets a coordinate, if those before
    /// do not tell its value.
    fn isolated(
        &mut self,
        lattice: &mut Lattice,
        work: &mut Work,
    ) -> Go<Vec<(Int, &Constraint, bool)>> {
        let mut bands = Vec::new();
        for band in &self.bands {
            if let (Some(lo), Some(hi), item) = (&band.lo, &band.hi, &self.items[band.of]) {
                let width = (&(hi - lo) * &Int::from(2)).max(Int::ZERO);
                let values = &(&width + &Int::ONE) * &item.g.abs();
                bands.push((values, (band.follows, width), &item.row));
            }
        }
        bands.sort_by(|a, b| a.1.cmp(&b.1));
        for (_, _, row) in &bands {
            let a = lattice.by_coordinates(&Int::ZERO, &row.a, work)?.1;
            if let Some((y, _)) = lattice.isolate(a, work)? {
                lattice.is[y] = Is::Bounded;
                self.bounded.push(y);
            }
        }
        Ok(bands.into_iter().map(|it| (it.0, it.2, it.1.0)).collect())
    }

    /// What each item says of a coordinate, by the bounds of its others; and a clash, if one is met. The denial of fact `k` is to be the
    /// column `first + 2·k`, and the fact the next. A coordinate with one value left is marked.
    pub fn facts(
        &mut self,
        lattice: &mut Lattice,
        first: usize,
        work: &mut Work,
    ) -> Go<(Vec<Fact>, Option<Terms>)> {
        self.isolated(lattice, work)?;
        let mut place = vec![usize::MAX; lattice.is.len()];
        (self.bounded.iter().enumerate()).for_each(|(k, &y)| place[y] = k);
        let mut items = Vec::new();
        for it in &self.items {
            let (c, a) = lattice.by_coordinates(&it.row.c, &it.row.a, work)?;
            items.push((
                a.iter().map(|it| place[it.0]).max(),
                a.len(),
                it.column,
                c,
                a,
            ));
        }
        items.sort_by_key(|it| (it.0, it.1));
        // (of each coordinate the lower and the upper bound, with the column that says so)
        let mut ends: Vec<[Option<(Int, usize)>; 2]> = vec![[None, None]; place.len()];
        let mut facts: Vec<Fact> = Vec::new();
        for _ in 0..LOWERED {
            let had = facts.len();
            for (.., column, c, a) in &items {
                let (mut most, mut why, mut open) =
                    (c.clone(), vec![(*column, Int::ONE)], Vec::new());
                for (y, k) in a {
                    match &ends[*y][usize::from(k.is_pos())] {
                        Some((end, by)) => {
                            most = &most + &work.times(k, end)?;
                            why.push((*by, k.abs()));
                        }
                        None => open.push(*y),
                    }
                }
                if open.is_empty() && most.is_neg() {
                    return Ok((facts, Some(why)));
                }
                for (j, (y, k)) in a
                    .iter()
                    .enumerate()
                    .filter(|it| open.iter().all(|y| *y == it.1.0))
                {
                    let [other, own] = [k.is_pos(), k.is_neg()].map(usize::from);
                    let rest = match &ends[*y][other] {
                        Some((end, _)) => &most - &work.times(k, end)?,
                        None => most.clone(),
                    };
                    work.product(&rest, k)?;
                    let end = if k.is_pos() {
                        (-&rest).div_ceil(k)
                    } else {
                        rest.div_floor(&-k)
                    };
                    let had = &mut ends[*y][own];
                    if had
                        .as_ref()
                        .is_some_and(|it| it.0 == end || (it.0 < end) == k.is_neg())
                    {
                        continue;
                    }
                    if let Some(k) = had.as_ref().and_then(|it| it.1.checked_sub(first)) {
                        facts[k / 2].spare = true;
                    }
                    if a.len() == 1 && k.abs().is_one() {
                        *had = Some((end, *column));
                        continue;
                    }
                    let (sign, denial) =
                        (Int::from(i128::from(k.signum())), first + 2 * facts.len());
                    let c = -work.times(&sign, &end)?;
                    let a = lattice.by_variables(&[(*y, sign)], work)?;
                    let mut why = why.clone();
                    if open.is_empty() {
                        why.remove(j + 1);
                    }
                    why.push((denial, k.abs()));
                    work.pay(4 * why.len() as u64)?;
                    facts.push(Fact {
                        row: Constraint { c, a, eq: false },
                        why,
                        spare: false,
                    });
                    *had = Some((end, denial + 1));
                }
            }
            if had == facts.len() {
                break;
            }
        }
        for (is, ends) in lattice.is.iter_mut().zip(ends) {
            if let [Some(lo), Some(hi)] = ends
                && lo.0 == hi.0
            {
                *is = Is::Known;
            }
        }
        Ok((facts, None))
    }
}

/// From a point of `t` at which its rows hold; it is left at another.
pub fn narrow(
    mut b: Bounds,
    t: &mut Tableau,
    lattice: &mut Lattice,
    work: &mut Work,
) -> Go<Narrow> {
    let ray = ray(&mut b, t, &lattice.vars, work)?;
    let mut bounded = std::mem::take(&mut b.bounded);
    let bands = b.isolated(lattice, work)?;
    let new = |y: &usize| lattice.is[*y] == Is::Bounded && !bounded.contains(y);
    bounded.extend(Vec::from_iter((0..lattice.is.len()).filter(new)));
    bounded.retain(|y| lattice.is[*y] == Is::Bounded);
    bounded.reverse();
    let mut place = vec![0; lattice.is.len()];
    (bounded.iter().enumerate()).for_each(|(k, &y)| place[y] = k);
    work.pay((4 * bounded.len() * (bands.len() + 2 * bounded.len())) as u64)?;
    let mut basis = vec![vec![Int::ZERO; bands.len()]; bounded.len()];
    for (j, (_, row, _)) in bands.iter().enumerate() {
        let all = lattice
            .by_coordinates(&Int::ZERO, &row.a, work)?
            .1
            .into_iter();
        for (y, k) in all.filter(|it| lattice.is[it.0] == Is::Bounded) {
            basis[place[y]][j] = k;
        }
    }
    let unit = |k| {
        (0..bounded.len())
            .map(|j| Int::from(i128::from(j == k)))
            .collect()
    };
    let by: Vec<Vec<Int>> = (0..bounded.len()).map(unit).collect();
    (basis.iter_mut().zip(&by)).for_each(|(it, own)| it.extend_from_slice(own));
    let follows = bands.iter().map(|it| it.2).collect();
    let (widths, bands) = bands.into_iter().map(|it| (it.0, it.1.a.clone())).unzip();
    let forms = Vec::new();
    let mut it = Narrow {
        forms,
        ray,
        bands,
        widths,
        basis,
        by,
        bounded,
        follows,
        held: 0,
    };
    it.reduce(lattice, work).map(|()| it)
}

/// How far each item can rise, where no other item says so. Of those that rise without end: a direction in which all do.
fn ray(b: &mut Bounds, t: &mut Tableau, vars: &[usize], work: &mut Work) -> Go<Vec<Int>> {
    let (mut ray, mut rises) = (vec![Int::ZERO; vars.len()], vec![false; b.items.len()]);
    let place = |x: &usize| vars.binary_search(x).expect("a variable of the lattice");
    for item in (0..b.items.len()).rev() {
        let Item { row, g, band, .. } = &b.items[item];
        let known =
            g.is_zero() || !b.bands[*band].follows || item < vars.len() && b.is_bounded(item);
        if known || rises[item] {
            continue;
        }
        let Some(along) = t.raise(&row.a, work)? else {
            let (n, d) = t.value(&row.c, &row.a, work)?;
            b.bound(item, Some(&n.div_ceil(&d)), work)?;
            continue;
        };
        for (it, rises) in b.items.iter().zip(&mut rises).filter(|it| !*it.1) {
            let mut slope = Int::ZERO;
            for (x, k) in &it.row.a {
                work.pay(4)?;
                if let Some(its) = at(&along, *x) {
                    slope = &slope + &work.times(k, its)?;
                }
            }
            *rises = slope.is_pos();
        }
        (along.iter()).for_each(|(x, k)| ray[place(x)] = &ray[place(x)] + k);
    }
    Ok(ray)
}
