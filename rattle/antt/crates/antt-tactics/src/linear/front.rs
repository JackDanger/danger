// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is done before the search: variables that differ by a constant become one, rows that have no part in what fails are dropped, and
//! the variables are put in order. The last is made least first: that with the longest coefficient, then one that stands for several
//! and that equations alone name, then that which most rows name beside another.

use super::tableau::{Go, Work, at, collected};
use super::{Answer, Constraint, Refutation};
use crate::int::Int;

const NONE: usize = usize::MAX;

/// The question over fewer variables.
pub struct Front {
    pub rows: Vec<Constraint>,
    /// of each row, the given one
    from: Vec<usize>,
    /// of each new variable, the least of those that it stands for
    pub least: Vec<usize>,
    /// of each given variable: the new one, unless it has none, and what is to be added
    of: Vec<(usize, i128)>,
    /// the equations by which variables were joined, each with its two; the place after the last variable stands for 0
    joins: Vec<(usize, [usize; 2])>,
}

/// The root of the variable's class, and by how much the variable is greater.
fn root(up: &mut [(usize, i128)], x: usize) -> (usize, i128) {
    let (mut at, mut more) = (x, 0);
    while up[at].0 != at {
        (more, at) = (more + up[at].1, up[at].0);
    }
    // (all on the way now hang on the root itself)
    let (mut on, mut left) = (x, more);
    while on != at {
        let (next, by) = std::mem::replace(&mut up[on], (at, left));
        (on, left) = (next, left - by);
    }
    (at, more)
}

impl Front {
    pub fn of(all: &[Constraint], vars: usize, work: &mut Work) -> Go<Front> {
        let alone = || Vec::from_iter((0..=vars).map(|x| (x, 0)));
        // (of each root: the least difference in its class, and its size)
        let (mut up, mut class, mut joins) = (alone(), vec![(0, 1); vars + 1], Vec::new());
        work.pay((vars + 4 * all.len()) as u64)?;
        for (i, row) in all
            .iter()
            .enumerate()
            .filter(|it| it.1.eq && it.1.c.bits() < 96)
        {
            let (x, y, k) = match &row.a[..] {
                [(x, k)] if k.bits() == 1 => (*x, vars, k),
                [(x, k), (y, l)] if k.bits() == 1 && (k + l).is_zero() => (*x, *y, k),
                _ => continue,
            };
            let ((x_root, x_more), (y_root, y_more)) = (root(&mut up, x), root(&mut up, y));
            let by = y_more - x_more - (&row.c * k).to_i128().expect("it is short");
            let (under, over, by) =
                match y_root == vars || x_root != vars && class[x_root].1 <= class[y_root].1 {
                    true => (x_root, y_root, by),
                    false => (y_root, x_root, -by),
                };
            let least = class[under].0 + by;
            if under != over && (over != vars || least >= 0) {
                class[over] = (least.min(class[over].0), class[over].1 + class[under].1);
                up[under] = (over, by);
                joins.push((i, [x, y]));
            }
        }
        let lowered = |x| {
            let (at, more) = root(&mut up, x);
            (at, more - class[at].0)
        };
        let mut of = Vec::from_iter((0..vars).map(lowered));
        // (of each class: its longest coefficient, whether it joins several that only equations name, how often rows name it beside another, and its first variable;
        // and the classes that rows tie)
        let (mut rank, mut tied, mut constants) =
            (vec![(0, true, 0, NONE); vars + 1], alone(), Vec::new());
        for row in all {
            work.pay(2 + 3 * row.a.len() as u64)?;
            let (mut more, mut group) = (Int::ZERO, vars);
            for (x, k) in &row.a {
                let (at, by) = of[*x];
                let (bits, tied_only, named, first) = rank[at];
                rank[at] = (
                    bits.max(k.bits()),
                    tied_only && row.eq && class[at].1 > 1,
                    named + usize::from(row.a.len() > 1),
                    first.min(*x),
                );
                if by != 0 {
                    more = &more + &work.times(k, &Int::from(by))?;
                }
                if at != vars {
                    let its = root(&mut tied, at).0;
                    group = if group == vars { its } else { group };
                    tied[its].0 = group;
                }
            }
            constants.push((more, group));
        }
        let mut live = vec![false; vars + 1];
        for (row, (more, group)) in all.iter().zip(&mut constants) {
            let sign = if more.is_zero() {
                row.c.signum()
            } else {
                (&row.c + more).signum()
            };
            *group = root(&mut tied, *group).0;
            live[*group] |= sign < 0 || row.eq && sign > 0;
        }
        let mut roots =
            Vec::from_iter((0..vars).filter(|&x| rank[x].3 != NONE && live[root(&mut tied, x).0]));
        roots.sort_unstable_by_key(|&x| rank[x]);
        let (mut place, mut least) = (vec![NONE; vars + 1], vec![0; roots.len()]);
        (roots.iter().enumerate()).for_each(|(k, &x)| place[x] = k);
        for (x, it) in of.iter_mut().enumerate() {
            it.0 = place[it.0];
            if it.0 != NONE && it.1 == 0 {
                least[it.0] = x;
            }
        }
        let (mut rows, mut from, mut a) = (Vec::new(), Vec::new(), Vec::new());
        for (i, (row, (more, group))) in all.iter().zip(constants).enumerate() {
            if live[group] {
                work.pay((8 + row.c.words() / 8 + 4 * row.a.len()) as u64)?;
                let named = row.a.iter().filter(|it| of[it.0].0 != NONE);
                a.extend(named.map(|(x, k)| (of[*x].0, k.clone())));
                a = collected(a);
                let (c, holds) = (&row.c + &more, |k: &Int| {
                    k.is_zero() || !row.eq && k.is_pos()
                });
                if holds(&c) && a.iter().all(|it| holds(&it.1)) {
                    a.clear();
                } else {
                    let (a, eq) = (std::mem::take(&mut a), row.eq);
                    rows.push(Constraint { c, a, eq });
                    from.push(i);
                }
            }
        }
        Ok(Front {
            rows,
            from,
            least,
            of,
            joins,
        })
    }

    /// The answer to the question as it was given.
    pub fn back(&self, all: &[Constraint], answer: Answer, work: &mut Work) -> Go<Answer> {
        let Refutation { given, mut blocks } = match answer {
            Answer::Refuted(it) => it,
            Answer::Values(at) => {
                let value =
                    |&(x, more): &(usize, i128)| at.get(x).unwrap_or(&Int::ZERO) + &Int::from(more);
                return Ok(Answer::Values(self.of.iter().map(value).collect()));
            }
            Answer::Stopped => return Ok(answer),
        };
        // (each joined variable with the equation that leads toward the least of its class, those farthest from it last)
        let (vars, mut way) = (self.of.len(), Vec::new());
        let (mut first, mut next) = (vec![NONE; vars + 1], Vec::new());
        for (x, y, i) in (self.joins.iter()).flat_map(|&(i, [x, y])| [(x, y, i), (y, x, i)]) {
            next.push((y, i, first[x]));
            first[x] = next.len() - 1;
        }
        let mut todo = Vec::from_iter(self.least.iter().chain([&vars]).map(|&x| (x, NONE)));
        while let Some((x, by)) = todo.pop() {
            let all = std::iter::successors(next.get(first[x]), |it| next.get(it.2));
            for &(y, i, _) in all.filter(|it| it.1 != by) {
                way.push((y, x, i));
                todo.push((y, i));
            }
        }
        // (of each variable its coefficient in a sum; of each new one, what is left over)
        let (mut sum, mut over) = (vec![Int::ZERO; vars + 1], vec![Int::ZERO; self.least.len()]);
        for block in &mut blocks {
            for (claim, _) in &mut block.claims {
                (claim.a.iter_mut()).for_each(|it| it.0 = self.least[it.0]);
                claim.a.sort_unstable_by_key(|it| it.0);
            }
            work.pay((way.len() + 4 * block.clash.len()) as u64)?;
            let mut clash = std::mem::take(&mut block.clash);
            let plain = clash.iter().all(|it| it.0 < given);
            for (fact, k) in &mut clash {
                *fact = (self.from.get(*fact)).map_or(*fact + all.len() - given, |it| *it);
                for (x, its) in all.get(*fact).iter().flat_map(|it| &it.a) {
                    let its = work.times(k, its)?;
                    if let Some(over) = over.get_mut(self.of[*x].0) {
                        *over = &*over + &its;
                    }
                    sum[*x] = &sum[*x] + &its;
                }
            }
            for &(x, toward, i) in way.iter().rev() {
                let mut k = std::mem::replace(&mut sum[x], Int::ZERO);
                // (what is left over may stay where it is)
                if let (Some(over), true) = (
                    over.get_mut(self.of[x].0),
                    plain && self.of[x].1 == 0 && k.is_neg(),
                ) {
                    let stays = k.clone().max(over.clone());
                    (k, *over) = (&k - &stays, &*over - &stays);
                }
                if !k.is_zero() {
                    let own = at(&all[i].a, x).expect("it is named");
                    clash.push((i, -work.times(own, &k)?));
                    sum[toward] = &sum[toward] + &k;
                }
            }
            (sum.iter_mut().chain(&mut over)).for_each(|it| *it = Int::ZERO);
            block.clash = collected(clash);
        }
        let given = all.len();
        Ok(Answer::Refuted(Refutation { given, blocks }))
    }
}
