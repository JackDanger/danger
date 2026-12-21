// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Eight floats.

use crate::Flags;
use core::marker::Model;
use core::ops::{Add, Div, Mul, Neg, Sub};
use core::simd::StdFloat;
use core::simd::prelude::*;

ghost {
  from Rattle.lanes.specs.Lanes use Lanes, Loads, floats_of, fold, fused, put, select, woven, zip
};
ghost { from Rattle.lanes.specs.Lanes use greater, lesser, lt, minus, nought, over, plus, times };
ghost { from RattleIeee.Arithmetic use sqrt };
ghost { from RattleIeee.Float use Float, binary32, canonicalize, neg };

#[derive(Clone, Copy)]
pub struct Floats(pub(crate) f32x8);

impl Model for Floats {
    ghost Value = { Lanes Float };
    ghost Floats = { λ list. floats_of list };
}

impl Floats {
    #[inline(always)]
    pub fn all(x: f32) -> Floats
        ensures { result ≡ λ _. canonicalize x }
    {
        Floats(f32x8::splat(x))
    }

    #[inline(always)]
    pub fn from_array(list: [f32; 8]) -> Floats
        ensures { result ≡ floats_of list }
    {
        Floats(f32x8::from_array(list))
    }

    #[inline(always)]
    pub fn load(list: &[f32], start: usize) -> Floats
        requires { start + 8 ≤ length list.now }
        ensures { Loads list.now start result }
    {
        Floats(f32x8::from_slice(list.split_at(start).1))
    }

    #[inline(always)]
    pub fn get(&self, lane: usize) -> f32
        requires { lane < 8 }
        ensures { canonicalize result ≡ self.now lane }
    {
        self.0.as_array()[lane]
    }

    #[inline(always)]
    pub fn set(&mut self, lane: usize, x: f32)
        requires { lane < 8 }
        ensures { self.new ≡ put self.old lane (canonicalize x) }
    {
        self.0.as_mut_array()[lane] = x;
    }

    /// Copies one lane to all.
    #[inline(always)]
    pub fn spread(&self, lane: usize) -> Floats
        requires { lane < 8 }
        ensures { result ≡ λ _. self.now lane }
    {
        Floats::all(self.get(lane))
    }

    #[inline(always)]
    pub fn select(flags: Flags, on_true: Floats, on_false: Floats) -> Floats
        ensures { result ≡ select flags on_true on_false }
    {
        Floats(flags.mask.select(on_true.0, on_false.0))
    }

    /// Zero in each lane whose flag is off.
    #[inline(always)]
    pub fn only(self, flags: Flags) -> Floats
        ensures { result ≡ select flags self λ _. nought }
    {
        Floats::select(flags, self, Floats::all(0.0))
    }

    #[inline(always)]
    pub fn below(self, other: Floats) -> Flags
        ensures { result ≡ zip lt self other }
    {
        Flags {
            mask: self.0.simd_lt(other.0),
        }
    }

    #[inline(always)]
    pub fn is_positive(self) -> Flags
        ensures { result ≡ λ i. lt nought (self i) }
    {
        Floats::all(0.0).below(self)
    }

    /// The optimizer makes one instruction of this, and of `max`.
    #[inline(always)]
    pub fn min(self, other: Floats) -> Floats
        ensures { result ≡ zip lesser self other }
    {
        Floats::select(self.below(other), self, other)
    }

    #[inline(always)]
    pub fn max(self, other: Floats) -> Floats
        ensures { result ≡ zip greater self other }
    {
        Floats::select(other.below(self), self, other)
    }

    #[inline(always)]
    pub fn mul_add(self, factor: Floats, term: Floats) -> Floats
        ensures { result ≡ fused self factor term }
    {
        Floats(self.0.mul_add(factor.0, term.0))
    }

    #[inline(always)]
    pub fn sqrt(self) -> Floats
        ensures { result ≡ λ i. sqrt binary32 (self i) }
    {
        Floats(self.0.sqrt())
    }

    #[inline(always)]
    pub fn least(self) -> Floats
        ensures { result ≡ fold lesser self }
    {
        let four = self.min(self.rotate::<4>());
        let two = four.min(four.rotate::<2>());
        two.spread(0).min(two.spread(1))
    }

    #[inline(always)]
    pub fn most(self) -> Floats
        ensures { result ≡ fold greater self }
    {
        let four = self.max(self.rotate::<4>());
        let two = four.max(four.rotate::<2>());
        two.spread(0).max(two.spread(1))
    }

    #[inline(always)]
    fn rotate<const BY: usize>(self) -> Floats
        ensures { result ≡ λ i. self (BY + i) }
    {
        Floats(self.0.rotate_elements_left::<BY>())
    }

    #[inline(always)]
    pub(crate) fn interleave(self, other: Floats) -> (Floats, Floats)
        ensures { (result.0 ≡ woven self other 0) × (result.1 ≡ woven self other 4) }
    {
        let (low, high) = self.0.interleave(other.0);
        (Floats(low), Floats(high))
    }
}

impl Add for Floats {
    type Output = Floats;
    ghost gives = { λ a b result. result ≡ zip plus a b };

    #[inline(always)]
    fn add(self, other: Floats) -> Floats {
        Floats(self.0 + other.0)
    }
}

impl Sub for Floats {
    type Output = Floats;
    ghost gives = { λ a b result. result ≡ zip minus a b };

    #[inline(always)]
    fn sub(self, other: Floats) -> Floats {
        Floats(self.0 - other.0)
    }
}

impl Neg for Floats {
    type Output = Floats;
    ghost gives = { λ a result. result ≡ λ i. canonicalize (neg (a i)) };

    #[inline(always)]
    fn neg(self) -> Floats {
        Floats(-self.0)
    }
}

impl Mul for Floats {
    type Output = Floats;
    ghost gives = { λ a b result. result ≡ zip times a b };

    #[inline(always)]
    fn mul(self, other: Floats) -> Floats {
        Floats(self.0 * other.0)
    }
}

impl Div for Floats {
    type Output = Floats;
    ghost gives = { λ a b result. result ≡ zip over a b };

    #[inline(always)]
    fn div(self, other: Floats) -> Floats {
        Floats(self.0 / other.0)
    }
}
