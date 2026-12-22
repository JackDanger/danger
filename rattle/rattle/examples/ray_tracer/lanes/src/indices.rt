// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Eight places in a table.

use crate::{Flags, Floats};
use core::marker::Model;
use core::simd::prelude::*;

ghost { from Rattle.lanes.specs.Lanes use Gathers, Lanes, Weaves, lanes_of, put, select };

/// A table may have over 2³² rows, and flags are quick only on lanes of their own width.
#[derive(Clone, Copy)]
pub struct Indices {
    low: u32x8,
    high: u32x8,
}

const WORD: usize = 1 << 32;

impl Model for Indices {
    ghost Value = { Lanes ℕ };
    ghost Indices = { λ low high. λ i. lanes_of 0 low i + lanes_of 0 high i * 2 ^ 32 };
}

impl Indices {
    #[inline(always)]
    pub fn all(index: usize) -> Indices
        ensures { result ≡ λ _. index }
    {
        let (low, high) = ((index % WORD) as u32, (index / WORD) as u32);
        Indices {
            low: Simd::splat(low),
            high: Simd::splat(high),
        }
    }

    #[inline(always)]
    pub fn from_array(list: [u32; 8]) -> Indices
        ensures { result ≡ lanes_of 0 list }
    {
        Indices {
            low: Simd::from_array(list),
            high: Simd::splat(0),
        }
    }

    #[inline(always)]
    pub fn get(&self, lane: usize) -> usize
        requires { lane < 8 }
        ensures { (i : ℕ) → i % 8 ≡ lane → result ≡ self.now i }
    {
        self.low.as_array()[lane] as usize + self.high.as_array()[lane] as usize * WORD
    }

    #[inline(always)]
    pub fn set(&mut self, lane: usize, index: usize)
        requires { lane < 8 }
        ensures { (i : ℕ) → self.new i ≡ put self.old lane index i }
    {
        self.low.as_mut_array()[lane] = (index % WORD) as u32;
        self.high.as_mut_array()[lane] = (index / WORD) as u32;
    }

    #[inline(always)]
    pub fn select(flags: Flags, on_true: Indices, on_false: Indices) -> Indices
        ensures { result ≡ select flags on_true on_false }
    {
        let low = flags.mask.select(on_true.low, on_false.low);
        Indices {
            low,
            high: flags.mask.select(on_true.high, on_false.high),
        }
    }

    /// Reads eight whole rows, and then transposes them.
    #[inline(always)]
    pub fn gather(&self, table: &[Floats]) -> [Floats; 8]
        requires { (i : ℕ) → i < 8 → self.now i < length table.now }
        ensures { Gathers table.now self.now result }
    {
        weave(weave(weave([
            table[self.get(0)],
            table[self.get(1)],
            table[self.get(2)],
            table[self.get(3)],
            table[self.get(4)],
            table[self.get(5)],
            table[self.get(6)],
            table[self.get(7)],
        ])))
    }
}

/// Three of these turn rows into columns.
#[inline(always)]
fn weave(rows: [Floats; 8]) -> [Floats; 8]
    ensures { Weaves rows result }
{
    let ((a, b), (c, d)) = (rows[0].interleave(rows[4]), rows[1].interleave(rows[5]));
    let ((e, f), (g, h)) = (rows[2].interleave(rows[6]), rows[3].interleave(rows[7]));
    [a, b, c, d, e, f, g, h]
}
