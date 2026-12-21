// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making a vector, and reading its lanes.

use crate::convert::From;
use crate::simd::{LaneCount, Simd, SimdElement, SupportedLaneCount};
use crate::slice::{chunk_at_mut, read_array};

/// The operations on `N` lanes of this type. Code that is generic in its lanes needs this bound.
pub trait Lanes<const N: usize>: SimdElement
where
    LaneCount<N>: SupportedLaneCount,
{
    fn splat(value: Self) -> Simd<Self, N>
        spec {
            λ run. total (λ _ _. no_effects) (λ _ _. ⊤) run
                (λ _ value result. result ≡ specs.simd.replicate N value)
        };

    fn from_array(array: [Self; N]) -> Simd<Self, N>
        spec { λ run. total (λ _ _. no_effects) (λ _ _. ⊤) run (λ _ array result. result ≡ array) };

    fn to_array(vector: Simd<Self, N>) -> [Self; N]
        spec { λ run. total (λ _ _. no_effects) (λ _ _. ⊤) run (λ _ vector result. result ≡ vector) };

    /// This and the next three give `None` where a lane at a time is as fast.
    fn reverse_lanes(vector: Simd<Self, N>) -> Option<Simd<Self, N>>
        spec {
            λ run. total (λ _ _. no_effects) (λ _ _. ⊤) run
                (λ _ vector result. specs.shuffles.IfSome result (specs.shuffles.Reverses N vector))
        };

    fn rotate_lanes(vector: Simd<Self, N>, by: usize, is_left: bool) -> Option<Simd<Self, N>>
        spec {
            λ run. total (λ _ _ _ _. no_effects) (λ _ _ _ _. ⊤) run (
                λ _ vector by is_left result.
                  specs.shuffles.IfSome result (specs.shuffles.Rotates N is_left vector by))
        };

    fn interleave_lanes(first: Simd<Self, N>, second: Simd<Self, N>) -> Option<(Simd<Self, N>, Simd<Self, N>)>
        spec {
            λ run. total (λ _ _ _. no_effects) (λ _ _ _. ⊤) run (
                λ _ first second result.
                  specs.shuffles.IfSome result λ it. specs.shuffles.Weaves N first second it.0 it.1)
        };

    fn deinterleave_lanes(first: Simd<Self, N>, second: Simd<Self, N>) -> Option<(Simd<Self, N>, Simd<Self, N>)>
        spec {
            λ run. total (λ _ _ _. no_effects) (λ _ _ _. ⊤) run (
                λ _ first second result.
                  specs.shuffles.IfSome result λ it. specs.shuffles.Alternates N first second it.0 it.1)
        };
}

impl<T: Lanes<N>, const N: usize> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    pub const LEN: usize = N;

    #[inline]
    pub fn len(&self) -> usize
        ensures { result ≡ N }
    {
        N
    }

    #[inline]
    pub fn splat(value: T) -> Self
        ensures { result ≡ specs.simd.replicate N value }
    {
        T::splat(value)
    }

    #[inline]
    pub fn from_array(array: [T; N]) -> Self
        ensures { result ≡ array }
    {
        T::from_array(array)
    }

    #[inline]
    pub fn to_array(self) -> [T; N]
        ensures { result ≡ self }
    {
        T::to_array(self)
    }

    /// Loads the slice's first `N` elements.
    #[inline]
    pub fn from_slice(slice: &[T]) -> Self
        ensures { result ≡ take N slice.now }
        panics_only_if { length slice.now < N }
    {
        if slice.len() < N {
            abort();
        }
        T::from_array(read_array(slice.split_at(N).0))
    }

    /// Stores over the slice's first `N` elements.
    #[inline]
    pub fn copy_to_slice(self, slice: &mut [T])
        ensures { slice.new ≡ self ++ drop N slice.old }
        panics_only_if { length slice.old < N }
    {
        if slice.len() < N {
            abort();
        }
        *chunk_at_mut(slice, 0) = T::to_array(self);
    }
}

impl<T: Lanes<N>, const N: usize> From<[T; N]> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    ghost from_gives = { λ array vector. vector ≡ array };

    #[inline]
    fn from(array: [T; N]) -> Self {
        T::from_array(array)
    }
}

impl<T: Lanes<N>, const N: usize> From<Simd<T, N>> for [T; N]
where
    LaneCount<N>: SupportedLaneCount,
{
    ghost from_gives = { λ vector array. array ≡ vector };

    #[inline]
    fn from(vector: Simd<T, N>) -> Self {
        T::to_array(vector)
    }
}

impl<T: Lanes<N> + Default, const N: usize> Default for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[inline]
    fn default() -> Self {
        T::splat(T::default())
    }
}
