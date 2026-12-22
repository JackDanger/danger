// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where blocks should end, by the symbols that occur before and after.

use crate::tokens::{ALL, END, NEAR};

/// The most marks.
const MARKS: usize = 256;

// What a header takes, for itself and for each symbol that occurs, in 256ths of a bit.
const HEADER: u32 = 150 * 256;
const SYMBOL: u32 = 870;

/// Places among the tokens at which a block may end, the first at the start, and how often each symbol
/// had been seen at each.
#[derive(Drop)]
pub(crate) struct Marks {
    places: [usize; MARKS],
    rows: Vec<[u32; ALL]>,
    ghost some: { (1 ≤ length rows) × (length rows ≤ types.cuts-MARKS) },
}

/// About the logarithm to base 2 of a number below 2^24, in 256ths.
#[inline(always)]
pub fn log(x: u32) -> u32 {
    let line = (((x & 0xff_ffff) as i32 as f32).to_bits() >> 15).wrapping_sub(127 << 8);
    let part = line & 255;
    line.wrapping_add(part.wrapping_mul(256 - part).wrapping_mul(88) >> 16)
}

/// About what the symbols between two rows take under a code of their own, in 256ths of a bit.
#[inline(always)]
fn weigh(a: &[u32; ALL], b: &[u32; ALL], from: usize, to: usize) -> u32
    requires { to ≤ types.tokens-ALL }
{
    let (mut k, mut all, mut top, mut less) = (from, 0u32, 0u32, 0u32);
    'symbols: while k < to {
        let count = b[k].wrapping_sub(a[k]);
        all = all.wrapping_add(count);
        top = if count > top { count } else { top };
        let gain = count.wrapping_mul(log(count));
        less = less.wrapping_add(if count == 0 {
            0
        } else {
            gain.wrapping_sub(SYMBOL)
        });
        k += 1;
    }
    if top > all / 2 {
        // That symbol has a code of one bit, and the others share the rest.
        let rest = all.wrapping_sub(top);
        let both = rest
            .wrapping_mul(log(rest))
            .wrapping_add(top.wrapping_mul(log(top)));
        return both.wrapping_add(all << 8).wrapping_sub(less);
    }
    all.wrapping_mul(log(all)).wrapping_sub(less)
}

impl Marks {
    pub(crate) fn new() -> Marks {
        Marks {
            places: [0; MARKS],
            rows: vec![[0; ALL]],
        }
    }

    pub(crate) fn len(&self) -> usize
        ensures { (result ≡ length self.now.rows) × (1 ≤ result) × (result ≤ types.cuts-MARKS) }
    {
        self.rows.len()
    }

    pub(crate) fn place(&self, mark: usize) -> usize {
        self.places[mark % MARKS]
    }

    /// Adds a mark, in place of the last if there are too many.
    pub(crate) fn add(&mut self, place: usize, seen: &[u32; ALL]) {
        self.rows.truncate(MARKS - 1);
        self.places[self.rows.len()] = place;
        self.rows.push(*seen);
    }

    /// Drops the marks before this one, and counts places from it on.
    pub(crate) fn start_at(&mut self, first: usize)
        requires { first < length self.old.rows }
    {
        let (start, mut mark) = (self.places[first], first);
        'marks: while mark < self.rows.len() {
            self.places[mark - first] = self.places[mark].wrapping_sub(start);
            self.rows[mark - first] = self.rows[mark];
            mark += 1;
        }
        self.rows.truncate(mark - first);
    }

    /// How often each symbol occurs in a block from a mark on.
    pub(crate) fn since(&self, mark: usize, seen: &[u32; ALL]) -> [u32; ALL]
        requires { mark < length self.now.rows }
    {
        let (before, mut counts, mut k) = (&self.rows[mark], [0u32; ALL], 0);
        'symbols: while k < ALL {
            counts[k] = seen[k].wrapping_sub(before[k]);
            k += 1;
        }
        counts[END] = 1;
        counts
    }

    pub(crate) fn between(&self, from: usize, to: usize) -> [u32; ALL]
        requires { (from < length self.now.rows) × (to < length self.now.rows) }
    {
        self.since(from, &self.rows[to])
    }

    /// About what a block between two marks takes, less its extra bits.
    fn price(&self, from: usize, to: usize) -> u32 {
        let last = self.rows.len() - 1;
        let (a, b) = (&self.rows[from.min(last)], &self.rows[to.min(last)]);
        weigh(a, b, 0, NEAR)
            .wrapping_add(weigh(a, b, NEAR, ALL))
            .wrapping_add(HEADER)
    }

    /// For each mark at which a block starts, the mark at which it ends. Neighbors are joined while that
    /// costs no bits, the best first.
    pub(crate) fn plan(&self) -> [u8; MARKS] {
        let last = self.rows.len() - 1;
        let (mut next, mut alone, mut joint) = ([0u8; MARKS], [0u32; MARKS], [0u32; MARKS]);
        let mut mark = 0;
        'parts: while mark < last {
            next[mark] = mark as u8 + 1;
            if last > 1 {
                alone[mark] = self.price(mark, mark + 1);
                joint[mark] = self.price(mark, mark + 2);
            }
            mark += 1;
        }
        let mut left = last;
        'joins: while left > 1 {
            let (mut best, mut before_best, mut gain) = (last, last, 0);
            let (mut before, mut at, mut turns) = (last, 0, left);
            'pairs: while turns > 1 {
                let after = next[at] as usize;
                let more = alone[at] as i64 + alone[after] as i64 - joint[at] as i64;
                if more >= gain {
                    (best, before_best, gain) = (at, before, more);
                }
                (before, at) = (at, after);
                turns -= 1;
            }
            if best == last {
                break;
            }
            let end = next[next[best] as usize];
            next[best] = end;
            alone[best] = joint[best];
            if (end as usize) < last {
                joint[best] = self.price(best, next[end as usize] as usize);
            }
            if before_best < last {
                joint[before_best] = self.price(before_best, end as usize);
            }
            left -= 1;
        }
        next
    }
}
