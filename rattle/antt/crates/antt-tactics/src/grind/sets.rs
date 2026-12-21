// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sets of numbers that share their lower parts, so that a set which grows or shrinks at its top costs a cell.

use antt_values::Map;

/// A set is a number: 0 is empty, and any other is a cell, with the greatest member and the set of the others.
#[derive(Default)]
pub struct Sets {
    cells: Vec<(u32, u32)>,
    known: Map<u64, u32>,
    unions: Map<u64, u32>,
    /// items of work that have not been paid for
    pub owed: u64,
}

fn pair(a: u32, b: u32) -> u64 {
    u64::from(a) << 32 | u64::from(b)
}

impl Sets {
    /// How many sets there are beside the empty one.
    pub fn len(&self) -> usize {
        self.cells.len()
    }

    pub fn bytes(&self) -> usize {
        self.cells.len() * 40 + self.unions.len() * 24
    }

    pub fn cell(&self, set: u32) -> Option<(u32, u32)> {
        Some(self.cells[set.checked_sub(1)? as usize])
    }

    /// The greatest first.
    pub fn members(&self, set: u32) -> impl Iterator<Item = u32> {
        std::iter::successors(self.cell(set), |it| self.cell(it.1)).map(|it| it.0)
    }

    /// `greatest` is above all members of `rest`.
    pub fn over(&mut self, greatest: u32, rest: u32) -> u32 {
        *self.known.entry(pair(greatest, rest)).or_insert_with(|| {
            self.owed += 3;
            self.cells.push((greatest, rest));
            self.cells.len() as u32
        })
    }

    fn all_over(&mut self, above: Vec<u32>, rest: u32) -> u32 {
        self.owed += above.len() as u64;
        (above.into_iter().rev()).fold(rest, |rest, x| self.over(x, rest))
    }

    pub fn both(&mut self, a: u32, b: u32) -> u32 {
        let (whole, mut above) = (pair(a.min(b), a.max(b)), Vec::new());
        let (mut a, mut b) = (a, b);
        let rest = loop {
            let (Some(x), Some(y)) = (self.cell(a), self.cell(b)) else {
                break a.max(b);
            };
            if a == b {
                break a;
            } else if let Some(&known) = self.unions.get(&pair(a.min(b), a.max(b))) {
                break known;
            }
            above.push(x.0.max(y.0));
            a = if x.0 >= y.0 { x.1 } else { a };
            b = if y.0 >= x.0 { y.1 } else { b };
        };
        if above.is_empty() {
            return rest;
        }
        let it = self.all_over(above, rest);
        self.owed += 2;
        self.unions.insert(whole, it);
        it
    }

    pub fn without(&mut self, set: u32, x: u32) -> u32 {
        let (mut above, mut at) = (Vec::new(), set);
        while let Some((y, rest)) = self.cell(at).filter(|it| it.0 >= x) {
            if y == x {
                return self.all_over(above, rest);
            }
            above.push(y);
            at = rest;
        }
        self.owed += above.len() as u64;
        set
    }
}
