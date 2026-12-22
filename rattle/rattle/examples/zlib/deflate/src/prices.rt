// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What symbols are likely to cost, by how often they were seen lately.

use blocks::{ALL, Blocks, NEAR, distance_extra, length_extra, length_symbol, log};

/// Where a table has the prices of lengths, of lengths from the greatest down, of distances by their
/// class, and of taking a byte off a length. Those of literals come first. Only a wide plan fills the last.
pub(crate) const LENGTHS: usize = 258;
pub(crate) const DOWN: usize = LENGTHS + 512;
pub(crate) const CLASSES: usize = DOWN + 259;
pub(crate) const SHORTER: usize = CLASSES + 32;
pub(crate) const PRICES: usize = SHORTER + 256;

/// The price of a length that no match has.
pub(crate) const NEVER: u64 = 1 << 60;

#[derive(Drop)]
pub(crate) struct Counts {
    lately: [u32; ALL],
    seen: [u32; ALL],
}

/// Two more than the symbol of the distance `back + 1`, or 0 for the symbol 0: a float's exponent and first digit.
#[inline(always)]
pub(crate) fn class(back: u32) -> u32 {
    ((((back & 0x7fff) * 2 + 1) as i32 as f32).to_bits() >> 22).wrapping_sub(254)
}

/// A step's price, in 256ths of a bit, stands above 32 bits. `all` is the logarithm of the counts' sum.
fn price(all: u32, count: u32, extra: usize) -> u64
    requires { extra ≤ 13 }
{
    let bits = all.wrapping_sub(log(count));
    let bits = if bits < 256 {
        256
    } else if bits > 3328 {
        3328
    } else {
        bits
    };
    (bits as u64 + 256 * extra as u64) << 32
}

impl Counts {
    /// A guess from the first bytes.
    pub(crate) fn new(data: &[u8]) -> Counts {
        let (mut lately, len, mut i) = ([8u32; ALL], data.len().min(4096), 0);
        'bytes: while i < len {
            let byte = data[i] as usize;
            lately[byte] = lately[byte].wrapping_add(2);
            i += 1;
        }
        i = 0;
        'matches: while i < 30 {
            lately[257 + i] = ((len + 1024) / (3 * i + 3)) as u32;
            lately[NEAR + i] = (i + 10) as u32;
            i += 1;
        }
        Counts {
            lately,
            seen: [0; ALL],
        }
    }

    /// Adds the symbols of the newest tokens, and lets the others fade.
    pub(crate) fn learn(&mut self, blocks: &Blocks) {
        let (seen, mut i) = (blocks.seen(), 0);
        'symbols: while i < ALL {
            let new = seen[i].wrapping_sub(self.seen[i]);
            self.lately[i] = (self.lately[i].wrapping_mul(3) / 4).wrapping_add(new << 3) | 1;
            self.seen[i] = seen[i];
            i += 1;
        }
    }

    /// Forgets all if matches are few, since their high prices may be what keeps them away. Says whether it did.
    pub(crate) fn doubt(&mut self) -> bool {
        let are_few = self.sum(257, 286).wrapping_mul(32) < self.sum(0, 256);
        if are_few {
            self.lately = Counts::new(&[]).lately;
        }
        are_few
    }

    /// Whether matches are over an eighth of literals.
    pub(crate) fn are_mixed(&self) -> bool {
        self.sum(257, 286).wrapping_mul(8) > self.sum(0, 256)
    }

    /// Whether a part has had under about 256 tokens lately. A steady count is 32 times that of a part.
    pub(crate) fn are_few(&self) -> bool {
        self.sum(0, 286) < 32 * 256
    }

    fn sum(&self, from: usize, to: usize) -> u32
        requires { to ≤ specs.ALL }
    {
        let (mut i, mut sum) = (from, 0u32);
        'symbols: while i < to {
            sum = sum.wrapping_add(self.lately[i]);
            i += 1;
        }
        sum
    }

    /// Whether literals are many, and take over about 6.4 bits each under a code for literals alone.
    pub(crate) fn are_dear(&self, were: bool) -> bool {
        let (all, mut less, mut i) = (self.sum(0, 256), 0u32, 0);
        'literals: while i < 256 {
            less = less.wrapping_add(self.lately[i].wrapping_mul(log(self.lately[i])));
            i += 1;
        }
        all > 8192
            && all.wrapping_mul(log(all)).wrapping_sub(less)
                > all.wrapping_mul(if were { 1600 } else { 1664 })
    }

    /// Below the price of a literal or a length stands how many bytes it is. A class is taken off its price.
    pub(crate) fn price(&self, table: &mut [u64])
        requires { types.prices-PRICES ≤ length table.old }
    {
        let (near, far, mut i) = (log(self.sum(0, 286)), log(self.sum(NEAR, NEAR + 30)), 0);
        'literals: while i < 256 {
            table[i] = price(near, self.lately[i], 0) | 1;
            i += 1;
        }
        let mut lengths = [0; 29];
        i = 0;
        'symbols: while i < 29 {
            lengths[i] = price(near, self.lately[257 + i], length_extra(i));
            i += 1;
        }
        i = 3;
        'lengths: while i <= 258 {
            table[LENGTHS + i] = lengths[length_symbol(i)] | i as u64;
            table[DOWN + 258 - i] = table[LENGTHS + i];
            i += 1;
        }
        i = 0;
        'classes: while i < 32 {
            let symbol = if i < 2 { 0 } else { i - 2 };
            table[CLASSES + i] = price(
                far,
                self.lately[NEAR + symbol],
                distance_extra(symbol),
            ).wrapping_sub(i as u64);
            i += 1;
        }
    }
}
