// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a comparison of vectors gives.

use crate::intrinsics;
use crate::marker::Model;
use crate::ops::{BitAnd, BitOr, BitXor, Not};
use crate::simd::{LaneCount, Lanes, Simd, SimdElement, SupportedLaneCount};

mod sealed {
    pub trait Sealed {}
}

/// A signed integer, which gives a mask's lanes their width. Only core implements it.
pub trait MaskElement: SimdElement + sealed::Sealed {}

/// A Boolean for each lane of a vector. A clause sees numbers, which are negative where it is set.
#[derive(Copy)]
pub struct Mask<T: MaskElement, const N: usize>
where
    LaneCount<N>: SupportedLaneCount,
{
    pub(super) lanes: Simd<T, N>,
}

impl<T: MaskElement, const N: usize> Model for Mask<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    ghost Value = { List T };
    ghost Mask = { λ lanes. lanes };
}

/// The operations on a mask of `N` lanes of this type.
pub trait MaskLanes<const N: usize>: MaskElement
where
    LaneCount<N>: SupportedLaneCount,
{
    /// Which lanes are set. Every impl gives `specs.simd.bools`, but a generic clause doesn't know that `Self` is `ℤ`.
    ghost bools: { List Self → List Bool };
    ghost keeps_length: { (lanes : List Self) → length (bools lanes) ≡ length lanes };

    fn splat(value: bool) -> Simd<Self, N>
        spec {
            λ run. total (λ _ _. no_effects) (λ _ _. ⊤) run
                (λ _ value result. bools result ≡ specs.simd.replicate N value)
        };

    fn from_bitmask(bitmask: u64) -> Simd<Self, N>
        spec {
            λ run. total (λ _ _. no_effects) (λ _ _. N ≤ 64) run
                (λ _ bitmask result. bools result ≡ specs.simd.low_bits N bitmask)
        };

    fn to_bitmask(lanes: Simd<Self, N>) -> u64
        spec {
            λ run. total (λ _ _. no_effects) (λ _ _. N ≤ 64) run
                (λ _ lanes result. result ≡ specs.simd.bitmask (bools lanes))
        };
}

/// A mask that chooses between two vectors.
pub trait Select<V> {
    ghost gives: { Self → V → V → V → Type 0 };

    /// Takes each lane from the first vector where this is set, and otherwise from the second.
    fn select(self, true_values: V, false_values: V) -> V
        ensures { gives self true_values false_values result };
}

// No supported count is over 64, but a proof can't learn that from the bound.
impl<T: MaskLanes<N>, const N: usize> Mask<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[inline]
    pub fn from_bitmask(bitmask: u64) -> Self
        ensures { T-MaskLanes.bools result ≡ specs.simd.low_bits N bitmask }
        panics_only_if { 64 < N }
    {
        if N > 64 {
            abort();
        }
        Mask { lanes: T::from_bitmask(bitmask) }
    }

    /// The first lane is the lowest bit.
    #[inline]
    pub fn to_bitmask(self) -> u64
        ensures bits { result ≡ specs.simd.bitmask (T-MaskLanes.bools self) }
        ensures count { (length (T-MaskLanes.bools self) ≡ N) × N ≤ 64 }
        ensures fits { result < 2 ^ N }
        panics_only_if { 64 < N }
    {
        if N > 64 {
            abort();
        }
        T::to_bitmask(self.lanes)
    }

    #[inline]
    pub fn splat(value: bool) -> Self
        ensures { T-MaskLanes.bools result ≡ specs.simd.replicate N value }
    {
        Mask { lanes: T::splat(value) }
    }

    /// A lane is -1 where the mask is set, and otherwise 0.
    #[inline]
    pub fn to_simd(self) -> Simd<T, N>
        ensures { result ≡ self }
    {
        self.lanes
    }

    #[inline]
    pub fn test(&self, index: usize) -> bool
        ensures { result ≡ specs.simd.get_or (T-MaskLanes.bools self.now) index false }
        panics_only_if { N ≤ index ⊎ 64 < N }
    {
        if index >= N {
            abort();
        }
        (self.to_bitmask() >> index) % 2 == 1
    }

    #[inline]
    pub fn any(self) -> bool
        ensures { result ≡ specs.simd.any (T-MaskLanes.bools self) }
        panics_only_if { 64 < N }
    {
        self.to_bitmask() != 0
    }

    #[inline]
    pub fn all(self) -> bool
        ensures { result ≡ specs.simd.all (T-MaskLanes.bools self) }
        panics_only_if { 64 < N }
    {
        let word = self.to_bitmask();
        word == every_lane::<N>()
    }

    #[inline]
    pub fn first_set(self) -> Option<usize>
        ensures first {
            let lanes = T-MaskLanes.bools self in
            result ≡ cond (specs.simd.any lanes) (Some (specs.simd.leading_unset lanes)) None
        }
        ensures fits { (index : ℕ) → result ≡ Some index → index < N }
        panics_only_if { 64 < N }
    {
        let word = self.to_bitmask();
        if word == 0 {
            return None;
        }
        Some(intrinsics::trailing_zeros(word) as usize)
    }
}

/// The bitmask of a mask that is all set.
#[inline]
pub(crate) fn every_lane<const N: usize>() -> u64
    requires { N ≤ 64 }
    ensures { result + 1 ≡ 2 ^ N }
{
    if N == 64 { u64::MAX } else { (1 << N) - 1 }
}

impl<T: MaskLanes<N>, const N: usize> Default for Mask<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    ghost is_default = { λ mask. T-MaskLanes.bools mask ≡ specs.simd.replicate N false };

    #[inline]
    fn default() -> Self {
        Self::splat(false)
    }
}

macro_rules! operator {
    ($T:ident: $Trait:ident $method:ident, $intrinsic:ident, $meaning:path) => {
        impl<const N: usize> $Trait for Mask<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = {
                λ a b result.
                  specs.simd.bools result ≡ specs.simd.zip_with $meaning (specs.simd.bools a) (specs.simd.bools b)
            };

            #[inline]
            fn $method(self, other: Self) -> Self {
                Mask { lanes: intrinsics::$intrinsic(self.lanes, other.lanes) }
            }
        }
    };
}

macro_rules! masks {
    ($($T:ident)*) => {$(
        impl sealed::Sealed for $T {}
        impl MaskElement for $T {}

        impl<const N: usize> MaskLanes<N> for $T
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost bools = { specs.simd.bools };

            #[inline]
            #[partial]
            fn splat(value: bool) -> Simd<$T, N> {
                intrinsics::simd_splat(if value { -1 } else { 0 })
            }

            #[inline]
            #[partial]
            fn from_bitmask(bitmask: u64) -> Simd<$T, N> {
                intrinsics::simd_select_bits(bitmask, intrinsics::simd_splat(-1), intrinsics::simd_splat(0))
            }

            #[inline]
            #[partial]
            fn to_bitmask(lanes: Simd<$T, N>) -> u64 {
                intrinsics::simd_to_bitmask(lanes)
            }
        }

        operator!($T: BitAnd bitand, simd_and, specs::Numbers::Simd::both);
        operator!($T: BitOr bitor, simd_or, specs::Numbers::Simd::either);
        operator!($T: BitXor bitxor, simd_xor, specs::Numbers::Simd::differ);

        impl<const N: usize> Not for Mask<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ mask result. specs.simd.bools result ≡ specs.simd.map not (specs.simd.bools mask) };

            #[inline]
            fn not(self) -> Self {
                Mask { lanes: intrinsics::simd_not(self.lanes) }
            }
        }
    )*};
}

masks!(i8 i16 i32 i64);
