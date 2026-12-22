// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The mathematical integers, and the ranges of the integer types. See `Integer.antt` and
//! `Value.antt`.

use mir::IntTy;
use std::cmp::Ordering;

/// A natural number of 256 bits.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[total]
struct Magnitude {
    high: u128,
    low: u128,
}

impl Magnitude {
    fn new(low: u128) -> Magnitude {
        Magnitude { high: 0, low }
    }

    fn add(self, other: Magnitude) -> Magnitude {
        let (low, carry) = self.low.overflowing_add(other.low);
        let (high, _) = self.high.carrying_add(other.high, carry);
        Magnitude { high, low }
    }

    fn sub(self, other: Magnitude) -> Magnitude {
        let (low, borrow) = self.low.overflowing_sub(other.low);
        let (high, _) = self.high.borrowing_sub(other.high, borrow);
        Magnitude { high, low }
    }

    /// Shifts by at most 128.
    fn shr(self, amount: u32) -> Magnitude {
        let carried = self.high.unbounded_shl(128u32.saturating_sub(amount));
        Magnitude {
            high: self.high.unbounded_shr(amount),
            low: self.low.unbounded_shr(amount) | carried,
        }
    }
}

/// An integer that is wide enough for the exact result of any one operator.
#[derive(Clone, Copy, PartialEq, Eq)]
#[total]
pub(crate) struct Integer {
    is_negative: bool,
    magnitude: Magnitude,
}

/// The number whose bits are all set, at this type's width.
fn all_ones(ty: IntTy) -> u128 {
    !u128::MAX.unbounded_shl(ty.width())
}

impl Integer {
    fn with_sign(is_negative: bool, magnitude: Magnitude) -> Integer {
        Integer {
            is_negative: is_negative && magnitude != Magnitude::new(0),
            magnitude,
        }
    }

    pub(crate) fn new(is_negative: bool, magnitude: u128) -> Integer {
        Integer::with_sign(is_negative, Magnitude::new(magnitude))
    }

    pub(crate) fn natural(magnitude: u64) -> Integer {
        Integer::new(false, magnitude as u128)
    }

    /// Reads the low bits as two's complement.
    #[inline]
    pub(crate) fn from_bits(ty: IntTy, bits: u128) -> Integer {
        let mask = all_ones(ty);
        if ty.is_signed() && bits & mask > mask / 2 {
            Integer::new(true, bits.wrapping_neg() & mask)
        } else {
            Integer::new(false, bits & mask)
        }
    }

    #[inline]
    pub(crate) fn to_bits(self, ty: IntTy) -> u128 {
        if self.is_negative {
            self.magnitude.low.wrapping_neg() & all_ones(ty)
        } else {
            self.magnitude.low & all_ones(ty)
        }
    }

    #[inline]
    pub(crate) fn wrap(self, ty: IntTy) -> Integer {
        Integer::from_bits(ty, self.to_bits(ty))
    }

    #[inline]
    pub(crate) fn fits(self, ty: IntTy) -> bool {
        self.wrap(ty) == self
    }

    pub(crate) fn clamp(self, ty: IntTy) -> Integer {
        if self.fits(ty) {
            return self;
        }

        let largest = if ty.is_signed() {
            all_ones(ty) / 2
        } else {
            all_ones(ty)
        };
        Integer::from_bits(ty, if self.is_negative { !largest } else { largest })
    }

    pub(crate) fn is_negative(self) -> bool {
        self.is_negative
    }

    /// This saturates, which it never does for a value of some type.
    pub(crate) fn magnitude(self) -> u128 {
        if self.magnitude.high == 0 {
            self.magnitude.low
        } else {
            u128::MAX
        }
    }

    pub(crate) fn to_u64(self) -> Option<u64> {
        if self.is_negative {
            None
        } else {
            u64::try_from(self.magnitude()).ok()
        }
    }

    pub(crate) fn compare(self, other: Integer) -> Ordering {
        match (self.is_negative, other.is_negative) {
            (false, false) => self.magnitude.cmp(&other.magnitude),
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (true, true) => other.magnitude.cmp(&self.magnitude),
        }
    }

    pub(crate) fn neg(self) -> Integer {
        Integer::with_sign(!self.is_negative, self.magnitude)
    }

    pub(crate) fn abs(self) -> Integer {
        Integer::with_sign(false, self.magnitude)
    }

    #[inline]
    pub(crate) fn add(self, other: Integer) -> Integer {
        if self.is_negative == other.is_negative {
            Integer::with_sign(self.is_negative, self.magnitude.add(other.magnitude))
        } else if self.magnitude >= other.magnitude {
            Integer::with_sign(self.is_negative, self.magnitude.sub(other.magnitude))
        } else {
            Integer::with_sign(other.is_negative, other.magnitude.sub(self.magnitude))
        }
    }

    pub(crate) fn sub(self, other: Integer) -> Integer {
        self.add(other.neg())
    }

    pub(crate) fn mul(self, other: Integer) -> Integer {
        let (low, high) = self.magnitude().carrying_mul(other.magnitude(), 0);
        Integer::with_sign(
            self.is_negative != other.is_negative,
            Magnitude { high, low },
        )
    }

    /// Rounds toward zero.
    pub(crate) fn checked_div(self, other: Integer) -> Option<Integer> {
        let quotient = self.magnitude().checked_div(other.magnitude())?;
        Some(Integer::new(self.is_negative != other.is_negative, quotient))
    }

    /// Divides by a power of two, and rounds down.
    pub(crate) fn shr(self, amount: u32) -> Integer {
        let one = Magnitude::new(1);
        if self.is_negative {
            Integer::with_sign(true, self.magnitude.sub(one).shr(amount).add(one))
        } else {
            Integer::with_sign(false, self.magnitude.shr(amount))
        }
    }
}
