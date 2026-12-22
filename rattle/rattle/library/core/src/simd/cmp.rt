// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparing vectors, lane by lane.

pub trait SimdPartialEq {
    type Mask;

    /// Which of a mask's lanes are set.
    ghost bools: { Self-Mask → List Bool };
    ghost equal: { Self → Self → List Bool };

    fn simd_eq(self, other: Self) -> Self::Mask
        ensures { bools result ≡ equal self other };

    fn simd_ne(self, other: Self) -> Self::Mask
        ensures { bools result ≡ specs.simd.map not (equal self other) };
}

pub trait SimdPartialOrd: SimdPartialEq {
    ghost less: { Self → Self → List Bool };
    ghost at_most: { Self → Self → List Bool };

    fn simd_lt(self, other: Self) -> Self::Mask
        ensures { Self-SimdPartialEq.bools result ≡ less self other };

    fn simd_le(self, other: Self) -> Self::Mask
        ensures { Self-SimdPartialEq.bools result ≡ at_most self other };

    fn simd_gt(self, other: Self) -> Self::Mask
        ensures { Self-SimdPartialEq.bools result ≡ less other self };

    fn simd_ge(self, other: Self) -> Self::Mask
        ensures { Self-SimdPartialEq.bools result ≡ at_most other self };
}

pub trait SimdOrd: SimdPartialOrd {
    ghost lesser: { Self → Self → Self };
    ghost greater: { Self → Self → Self };

    fn simd_min(self, other: Self) -> Self
        ensures { result ≡ lesser self other };

    fn simd_max(self, other: Self) -> Self
        ensures { result ≡ greater self other };

    /// It panics if `low` is above `high` in any lane.
    fn simd_clamp(self, low: Self, high: Self) -> Self
        ensures { result ≡ lesser (greater self low) high };
}
