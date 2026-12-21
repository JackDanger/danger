// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors of four lanes. Their contracts are about each lane alone, so a caller's proof is that of scalar code.

use crate::intrinsics::choose_bits;
use crate::num::elementary::exact::Real;
use crate::ops::{Add, BitAnd, Div, Mul, Shl, Shr, Sub};
use crate::simd::casts::{reals_to_words, words_to_reals};
use crate::simd::cmp::SimdPartialOrd;
use crate::simd::num::SimdFloat;
use crate::simd::{Select, Simd, StdFloat};

ghost {
  from Rattle.core.specs.Numbers.Elementary.Models.Four use Are, Each, Marks, lane, real, word
};
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Ops use abs, from_bits, mul_add, to_bits };

#[derive(Clone, Copy)]
pub(crate) struct Reals {
    pub(super) lanes: Simd<f64, 4>,
}

#[derive(Clone, Copy)]
pub(super) struct Words {
    pub(super) lanes: Simd<u64, 4>,
}

#[inline]
pub(super) fn reals(value: Real) -> Reals
    ensures { Each λ i. real result.lanes i ≡ value }
{
    Reals {
        lanes: Simd::splat(choose_bits(value)),
    }
}

#[inline]
pub(super) fn words(value: u64) -> Words
    ensures { Each λ i. word result.lanes i ≡ value }
{
    Words {
        lanes: Simd::splat(value),
    }
}

impl Reals {
    #[inline]
    pub(super) fn of(a: Real, b: Real, c: Real, d: Real) -> Reals
        ensures { Are (real result.lanes) a b c d }
    {
        Reals {
            lanes: Simd::from_array([
                choose_bits(a),
                choose_bits(b),
                choose_bits(c),
                choose_bits(d),
            ]),
        }
    }

    #[inline]
    pub(super) fn from_bits(bits: Words) -> Reals
        ensures { Each λ i. real result.lanes i ≡ from_bits (word bits.lanes i) }
    {
        Reals {
            lanes: words_to_reals(bits.lanes),
        }
    }

    #[inline]
    pub(super) fn to_bits(self) -> Words
        ensures { Each λ i. word result.lanes i ≡ to_bits (lane self.lanes i) }
        ensures of_numbers {
            Each λ i. specs.f64.NotNan (real self.lanes i) → word result.lanes i ≡ to_bits (real self.lanes i)
        }
    {
        Words {
            lanes: reals_to_words(self.lanes),
        }
    }

    #[inline]
    pub(super) fn abs(self) -> Reals
        ensures { Each λ i. real result.lanes i ≡ abs (real self.lanes i) }
    {
        Reals {
            lanes: self.lanes.abs(),
        }
    }

    #[inline]
    pub(super) fn sqrt(self) -> Reals
        ensures { Each λ i. real result.lanes i ≡ specs.simd.f64.sqrt (real self.lanes i) }
    {
        Reals {
            lanes: self.lanes.sqrt(),
        }
    }

    #[inline]
    pub(super) fn mul_add(self, factor: Reals, term: Reals) -> Reals
        ensures {
            Each λ i. real result.lanes i ≡ mul_add (real self.lanes i) (real factor.lanes i) (real term.lanes i)
        }
    {
        Reals {
            lanes: self.lanes.mul_add(factor.lanes, term.lanes),
        }
    }

    #[inline]
    pub(super) fn linear(self, factor: Real, term: Real) -> Reals
        ensures { Each λ i. real result.lanes i ≡ mul_add (real self.lanes i) factor term }
    {
        self.mul_add(reals(factor), reals(term))
    }

    /// A bit for each lane that is below that of `other`.
    #[inline]
    pub(super) fn where_below(self, other: Reals) -> u64
        ensures { Marks result λ i. specs.simd.f64.lt (real self.lanes i) (real other.lanes i) ≡ true }
    {
        self.lanes.simd_lt(other.lanes).to_bitmask()
    }

    #[inline]
    pub(super) fn where_at_most(self, other: Reals) -> u64
        ensures { Marks result λ i. specs.simd.f64.le (real self.lanes i) (real other.lanes i) ≡ true }
    {
        self.lanes.simd_le(other.lanes).to_bitmask()
    }

    /// `if self < other { yes } else { no }`, lane by lane.
    #[inline]
    pub(super) fn if_below(self, other: Reals, yes: Reals, no: Reals) -> Reals
        ensures {
            Each λ i.
                real result.lanes i
                ≡ cond (specs.simd.f64.lt (real self.lanes i) (real other.lanes i)) (real yes.lanes i) (real no.lanes i)
        }
    {
        Reals {
            lanes: self.lanes.simd_lt(other.lanes).select(yes.lanes, no.lanes),
        }
    }

    #[inline]
    pub(super) fn if_at_most(self, other: Reals, yes: Reals, no: Reals) -> Reals
        ensures {
            Each λ i.
                real result.lanes i
                ≡ cond (specs.simd.f64.le (real self.lanes i) (real other.lanes i)) (real yes.lanes i) (real no.lanes i)
        }
    {
        Reals {
            lanes: self.lanes.simd_le(other.lanes).select(yes.lanes, no.lanes),
        }
    }
}

impl Words {
    #[inline]
    pub(super) fn of(a: u64, b: u64, c: u64, d: u64) -> Words
        ensures { Are (word result.lanes) a b c d }
    {
        Words {
            lanes: Simd::from_array([a, b, c, d]),
        }
    }

    #[inline]
    pub(super) fn parts(self) -> (u64, u64, u64, u64)
        ensures { Are (word self.lanes) result.0 result.1 result.2 result.3 }
    {
        let [a, b, c, d] = self.lanes.to_array();
        (a, b, c, d)
    }

    #[inline]
    pub(super) fn fraction(self) -> Words
        ensures { Each λ i. word result.lanes i ≡ word self.lanes i % 2 ^ 52 }
    {
        Words {
            lanes: self.lanes & Simd::splat(0xf_ffff_ffff_ffff),
        }
    }

    #[inline]
    pub(super) fn low_half(self) -> Words
        ensures { Each λ i. word result.lanes i ≡ word self.lanes i % 2 ^ 32 }
    {
        Words {
            lanes: self.lanes & Simd::splat(0xffff_ffff),
        }
    }

    /// It stays in its place.
    #[inline]
    pub(super) fn high_half(self) -> Words
        ensures { Each λ i. word result.lanes i ≡ word self.lanes i / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 }
    {
        Words {
            lanes: self.lanes & Simd::splat(0xffff_ffff_0000_0000),
        }
    }

    #[inline]
    pub(super) fn where_below(self, other: Words) -> u64
        ensures { Marks result λ i. specs.simd.u64.lt (word self.lanes i) (word other.lanes i) ≡ true }
    {
        self.lanes.simd_lt(other.lanes).to_bitmask()
    }
}

macro_rules! arithmetic {
    ($($Trait:ident $name:ident for $T:ident: $gives:path;)*) => {$(
        impl $Trait for $T {
            type Output = $T;

            ghost gives = { λ a b result. $gives a.lanes b.lanes result.lanes };

            #[inline]
            fn $name(self, other: $T) -> $T {
                $T { lanes: self.lanes.$name(other.lanes) }
            }
        }
    )*};
}

arithmetic! {
    Add add for Reals: specs::Numbers::Elementary::Models::Four::AreSums;
    Sub sub for Reals: specs::Numbers::Elementary::Models::Four::AreDifferences;
    Mul mul for Reals: specs::Numbers::Elementary::Models::Four::AreProducts;
    Div div for Reals: specs::Numbers::Elementary::Models::Four::AreQuotients;
    Add add for Words: specs::Numbers::Elementary::Models::Four::AreWrappedSums;
    BitAnd bitand for Words: specs::Numbers::Elementary::Models::Four::AreMasked;
}

impl Shl<u64> for Words {
    type Output = Words;

    ghost gives = { λ a amount result. Each λ i. word result.lanes i ≡ specs.simd.u64.shl (word a.lanes i) amount };

    #[inline]
    fn shl(self, amount: u64) -> Words {
        Words {
            lanes: self.lanes << Simd::splat(amount),
        }
    }
}

impl Shr<u64> for Words {
    type Output = Words;

    ghost gives = { λ a amount result. Each λ i. word result.lanes i ≡ specs.simd.u64.shr (word a.lanes i) amount };

    #[inline]
    fn shr(self, amount: u64) -> Words {
        Words {
            lanes: self.lanes >> Simd::splat(amount),
        }
    }
}
