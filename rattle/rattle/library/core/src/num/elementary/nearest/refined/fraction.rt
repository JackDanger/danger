// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers from 0 up to 1, with a fixed number of places.

use crate::intrinsics::truncating_cast;
use crate::num::elementary::nearest::limbs::{add, complement, divide, multiply};

/// The lowest limb is first. An operation that rounds goes down, by at most one in the last place.
#[derive(Clone, Copy)]
pub(super) struct Fraction<const N: usize> {
    pub(super) limbs: [u64; N],

    ghost fit: { specs.limbs.AreLimbs limbs },
    ghost count: { specs.fractions.IsCount N },
}

impl<const N: usize> Fraction<N> {
    #[inline]
    pub(super) fn zero() -> Fraction<N>
        requires { specs.fractions.IsCount N }
        ensures { specs.limbs.number result.limbs ≡ 0 }
    {
        Fraction { limbs: [0; N] }
    }

    /// It adds `digits / 2^places`.
    #[inline]
    pub(super) fn plus(self, digits: u64, places: u64) -> Fraction<N>
        requires { places ≤ 64 * N }
        ensures { specs.fractions.Adds N self.limbs digits places result.limbs }
    {
        let mut limbs = self.limbs;
        add(&mut limbs, digits, 64 * N as u64 - places);
        Fraction { limbs }
    }

    /// `1 - self`
    #[inline]
    pub(super) fn lack(self) -> Fraction<N>
        ensures { specs.fractions.Lacks N self.limbs result.limbs }
    {
        let mut limbs = self.limbs;
        complement(&mut limbs);
        Fraction { limbs }
    }

    #[inline]
    pub(super) fn over(self, divisor: u64) -> Fraction<N>
        requires { 0 < divisor }
        ensures { specs.fractions.Divides N self.limbs divisor result.limbs }
    {
        let mut limbs = self.limbs;
        divide(&mut limbs, divisor);
        Fraction { limbs }
    }

    /// The product, and whether it fits.
    #[inline]
    pub(super) fn multiple(self, factor: u64) -> (Fraction<N>, bool)
        ensures { specs.fractions.Scales N self.limbs factor result.0.limbs result.1 }
    {
        let mut limbs = self.limbs;
        let fits = multiply(&mut limbs, factor);
        (Fraction { limbs }, fits)
    }

    #[inline]
    pub(super) fn halved(self, times: u128) -> Fraction<N>
        requires { specs.fractions.IsCount N }
        ensures { specs.fractions.Halves N self.limbs times result.limbs }
    {
        if times == 0 {
            return self;
        }
        if times > 64 * N as u128 {
            return Fraction::zero();
        }
        self.times(Fraction::zero().plus(1, times as u64))
    }

    #[inline]
    pub(super) fn times(self, other: Fraction<N>) -> Fraction<N>
        ensures { specs.fractions.Multiplies N self.limbs other.limbs result.limbs }
    {
        // Nearly all of a mark's limbs are 0.
        let (factors, mut index) = (other.limbs, 0);
        while index + 2 < N && factors[index] == 0 {
            index += 1;
        }

        let mut product = Fraction::zero();
        while index < N {
            product = self.add_row(product, factors[index]);
            index += 1;
        }
        product
    }

    /// `(sum + self * factor) / 2^64`
    #[inline(always)]
    fn add_row(self, sum: Fraction<N>, factor: u64) -> Fraction<N>
        ensures { specs.fractions.AddsRow self.limbs sum.limbs factor result.limbs }
    {
        let (mut limbs, mut index) = ([0; N], 0);
        let mut carry = mul_add(self.limbs[0], factor, sum.limbs[0], 0).1;
        while index + 1 < N {
            let (low, high) = mul_add(self.limbs[index + 1], factor, sum.limbs[index + 1], carry);
            limbs[index] = low;
            carry = high;
            index += 1;
        }
        limbs[index] = carry;
        Fraction { limbs }
    }

    /// Whether it is above the other by more than 2^lost in the last place.
    pub(super) fn surely_exceeds(self, other: Fraction<N>, lost: u64) -> bool
        ensures { specs.fractions.SurelyExceeds N self.limbs other.limbs lost result }
    {
        let (limbs, mut limit) = (self.limbs, other.limbs);
        if lost > 64 * N as u64 {
            return false;
        }
        if add(&mut limit, 1, lost) > 0 {
            return false;
        }
        exceeds(limbs, limit)
    }
}

/// The low and the high word of `a * b + c + d`.
#[inline(always)]
pub(super) fn mul_add(a: u64, b: u64, c: u64, d: u64) -> (u64, u64)
    ensures { result.0 + result.1 * 2 ^ 64 ≡ a * b + c + d }
{
    let wide = a as u128 * b as u128 + c as u128 + d as u128;
    (truncating_cast(wide), (wide >> 64) as u64)
}

#[inline]
fn exceeds<const N: usize>(left: [u64; N], right: [u64; N]) -> bool
    requires { specs.limbs.AreLimbs left × specs.limbs.AreLimbs right }
    ensures { specs.fractions.ExceedsBelow left right N result }
{
    let (mut exceeds, mut index) = (false, 0);
    while index < N {
        if left[index] != right[index] {
            exceeds = left[index] > right[index];
        }
        index += 1;
    }
    exceeds
}
