// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A float, of which a contract sees all but the bits of a NaN.

use core::marker::Model;
use core::ops::{Add, Mul, Sub};

ghost { from Rattle.kernel.specs.Tests use bits, float, fma };
ghost { from Rattle.lanes.specs.Lanes use greater, lesser, lt, minus, plus, times };
ghost { from RattleIeee.Arithmetic use sqrt };
ghost { from RattleIeee.Float use Float, binary32, canonicalize, neg };

#[derive(Clone, Copy)]
pub struct Number(f32);

impl Model for Number {
    ghost Value = { Float };
    ghost Number = { λ x. canonicalize x };
}

impl Number {
    #[inline(always)]
    pub fn new(x: f32) -> Number
        ensures { result ≡ canonicalize x }
    {
        Number(x)
    }

    #[inline(always)]
    pub fn from_bits(word: u32) -> Number
        ensures { result ≡ float word }
    {
        Number(f32::from_bits(word))
    }

    /// What is below anything isn't a NaN.
    #[inline(always)]
    pub fn to_bits(self) -> u32
        ensures { (x : Float) → lt self x ≡ true → result ≡ bits self }
    {
        self.0.to_bits()
    }

    #[inline(always)]
    pub fn below(self, other: Number) -> bool
        ensures { result ≡ lt self other }
    {
        self.0 < other.0
    }

    #[inline(always)]
    pub fn min(self, other: Number) -> Number
        ensures { result ≡ lesser self other }
    {
        if self.below(other) { self } else { other }
    }

    #[inline(always)]
    pub fn max(self, other: Number) -> Number
        ensures { result ≡ greater self other }
    {
        if other.below(self) { self } else { other }
    }

    #[inline(always)]
    pub fn sqrt(self) -> Number
        ensures { result ≡ sqrt binary32 self }
    {
        Number(self.0.sqrt())
    }

    #[inline(always)]
    pub fn mul_add(self, factor: Number, term: Number) -> Number
        ensures { result ≡ fma self factor term }
    {
        Number(self.0.mul_add(factor.0, term.0))
    }

    #[inline(always)]
    pub fn mul_sub(self, factor: Number, term: Number) -> Number
        ensures { result ≡ fma self factor (neg term) }
    {
        Number(self.0.mul_add(factor.0, -term.0))
    }

    #[inline(always)]
    pub fn less_square(self, x: Number) -> Number
        ensures { result ≡ fma (neg x) x self }
    {
        Number((-x.0).mul_add(x.0, self.0))
    }
}

impl Add for Number {
    type Output = Number;
    ghost gives = { λ a b result. result ≡ plus a b };

    #[inline(always)]
    fn add(self, other: Number) -> Number {
        Number(self.0.add(other.0))
    }
}

impl Sub for Number {
    type Output = Number;
    ghost gives = { λ a b result. result ≡ minus a b };

    #[inline(always)]
    fn sub(self, other: Number) -> Number {
        Number(self.0.sub(other.0))
    }
}

impl Mul for Number {
    type Output = Number;
    ghost gives = { λ a b result. result ≡ times a b };

    #[inline(always)]
    fn mul(self, other: Number) -> Number {
        Number(self.0.mul(other.0))
    }
}
