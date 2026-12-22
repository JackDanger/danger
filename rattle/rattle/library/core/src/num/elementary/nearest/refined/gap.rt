// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares a power with a mark exactly.

use super::compare::{odd_and_twos, ratio};
use crate::marker::Model;
use crate::num::elementary::nearest::marks::ONE;

/// Whether `base^exponent` is the value.
pub(super) fn is_exact(base: u64, is_negative: bool, exponent: u64, value: u64) -> bool
    requires { specs.vast.AreGiven base exponent value }
    ensures { result ≡ true → specs.vast.IsExact base is_negative exponent value }
{
    Gap::new(base, is_negative, exponent, value).is_zero()
}

/// `over^p * 1^q - under^p * value^q`, with each mark times 2^1075. It has the sign of `(over / under)^(p / q) - value`.
#[derive(Clone, Copy)]
struct Gap {
    over: u64,
    under: u64,
    value: u64,
    p: u128,
    q: u128,
}

impl Model for Gap {
    ghost Value = { specs.vast.Gap };
    ghost Gap = { λ over under value p q. record { over = over; under = under; value = value; p = p; q = q } };
}

impl Gap {
    #[inline]
    fn new(base: u64, is_negative: bool, exponent: u64, value: u64) -> Gap
        requires { specs.vast.AreGiven base exponent value }
        ensures { specs.vast.IsGapOf base is_negative exponent value result }
    {
        let (p, q) = ratio(exponent);
        let (over, under) = if is_negative {
            (ONE, base)
        } else {
            (base, ONE)
        };
        Gap {
            over,
            under,
            value,
            p,
            q,
        }
    }

    /// The two sides need the same twos, and the same odd part. One of `over` and `under` is 1.
    fn is_zero(self) -> bool
        requires { specs.vast.IsInRange self }
        ensures { result ≡ eqb (specs.vast.left self) (specs.vast.right self) }
    {
        let (over, over_twos) = odd_and_twos(self.over);
        let (under, under_twos) = odd_and_twos(self.under);
        let (value, value_twos) = odd_and_twos(self.value);
        if under != 1
            || self.p * over_twos + self.q * 1075 != self.p * under_twos + self.q * value_twos
        {
            return false;
        }
        are_equal_powers(over, self.p, value, self.q)
    }
}

/// If they are equal and p is at least q, then a divides b, and `a^(p - q)` is `(b / a)^q`.
fn are_equal_powers(mut a: u64, mut p: u128, mut b: u64, mut q: u128) -> bool
    requires { (0 < a) × (0 < b) × (0 < q) }
    ensures { result ≡ eqb (a ^ p) (b ^ q) }
{
    while a > 1 && p > 0 {
        if p < q {
            (a, p, b, q) = (b, q, a, p);
        }
        if b % a != 0 {
            return false;
        }
        b /= a;
        p -= q;
    }
    b == 1
}
