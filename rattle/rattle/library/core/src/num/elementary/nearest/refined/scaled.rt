// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers from 0 up to 1, with a fixed number of digits.

use super::fraction::Fraction;
use crate::num::elementary::nearest::marks::digits_and_twos;

/// `fraction / 2^halvings`. The factors of a product need fractions of at least a half.
#[derive(Clone, Copy)]
pub(super) struct Scaled<const N: usize> {
    pub(super) fraction: Fraction<N>,
    pub(super) halvings: u128,
}

impl<const N: usize> Scaled<N> {
    /// The mark over 2^1024.
    pub(super) fn of_mark(mark: u64) -> Scaled<N>
        requires { specs.fractions.IsCount N × specs.marks.IsPositive mark }
        ensures { specs.fractions.IsMark N mark (result.fraction.limbs, result.halvings) }
    {
        let (mut digits, twos) = digits_and_twos(mark);
        let mut halvings = 2045 - twos;
        while digits < 0x20_0000_0000_0000 {
            digits *= 2;
            halvings += 1;
        }
        Scaled {
            fraction: Fraction::zero().plus(digits, 54),
            halvings: halvings as u128,
        }
    }

    #[inline]
    pub(super) fn times(self, other: Scaled<N>) -> Scaled<N>
        requires left { specs.fractions.IsFull N self.fraction.limbs }
        requires right { specs.fractions.IsFull N other.fraction.limbs }
        requires room { specs.fractions.IsCount N × (self.halvings + other.halvings + 1 < 2 ^ 128) }
        ensures {
            specs.fractions.IsProduct N (self.fraction.limbs, self.halvings) (other.fraction.limbs, other.halvings)
                (result.fraction.limbs, result.halvings)
        }
    {
        let product = self.fraction.times(other.fraction);
        let halvings = self.halvings + other.halvings;
        let (twice, fits) = product.multiple(2);
        if fits {
            return Scaled {
                fraction: twice,
                halvings: halvings + 1,
            };
        }
        Scaled {
            fraction: product,
            halvings,
        }
    }

    pub(super) fn power(self, exponent: u128) -> Scaled<N>
        requires full { specs.fractions.IsFull N self.fraction.limbs }
        requires room { specs.fractions.IsCount N × (0 < exponent) × (exponent * (self.halvings + 1) < 2 ^ 128) }
        ensures {
            specs.fractions.IsPower N (self.fraction.limbs, self.halvings) exponent
                (result.fraction.limbs, result.halvings)
        }
    {
        let (mut power, mut place) = (self, exponent.ilog2());
        while place > 0 {
            place -= 1;
            power = power.times(power);
            if (exponent >> place) % 2 == 1 {
                power = power.times(self);
            }
        }
        power
    }

    /// It is `None` if they differ only in the last `lost` places, or so.
    pub(super) fn exceeds(self, other: Scaled<N>, lost: u64) -> Option<bool>
        requires { specs.fractions.IsCount N }
        ensures {
            specs.fractions.Compares N (self.fraction.limbs, self.halvings) (other.fraction.limbs, other.halvings)
                lost result
        }
    {
        let left = self
            .fraction
            .halved(self.halvings.saturating_sub(other.halvings));
        let right = other
            .fraction
            .halved(other.halvings.saturating_sub(self.halvings));
        if left.surely_exceeds(right, lost) {
            return Some(true);
        }
        if right.surely_exceeds(left, lost) {
            return Some(false);
        }
        None
    }
}
