// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads and stores of some of a vector's lanes. A lane that is past the slice's end is left out.

use crate::simd::{LaneCount, Lanes, Mask, MaskLanes, Simd, SupportedLaneCount};

impl<T: Lanes<N>, const N: usize> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    /// The lanes past the slice's end come from `or`.
    #[inline]
    pub fn load_or(slice: &[T], or: Self) -> Self
        ensures { specs.simd.Gathers N result slice.now (λ _. true) (λ i. i) or }
    {
        if N <= slice.len() {
            return Self::from_slice(slice);
        }

        let or = or.to_array();
        let (mut to, mut i) = (or, 0);
        while i < N {
            to[i] = element_or(true, slice, i, or[i]);
            i += 1;
        }
        Self::from_array(to)
    }

    /// So do the lanes that aren't enabled.
    #[inline]
    pub fn load_select<M: MaskLanes<N>>(slice: &[T], enable: Mask<M, N>, or: Self) -> Self
        ensures { specs.simd.Gathers N result slice.now (specs.simd.is_set (M-MaskLanes.bools enable)) (λ i. i) or }
        panics_only_if { 64 < N }
    {
        let or = or.to_array();
        let (mut to, mut i) = (or, 0);
        while i < N {
            to[i] = element_or(enable.test(i), slice, i, or[i]);
            i += 1;
        }
        Self::from_array(to)
    }

    #[inline]
    pub fn store_select<M: MaskLanes<N>>(self, slice: &mut [T], enable: Mask<M, N>)
        ensures same_length { length slice.new ≡ length slice.old }
        ensures lanes {
            specs.simd.Gathers (length slice.old) slice.new self
                (specs.simd.is_set (M-MaskLanes.bools enable)) (λ i. i) slice.old
        }
        panics_only_if { 64 < N }
    {
        let (from, mut i) = (self.to_array(), 0);
        let end = N.min(slice.len());
        while i < end {
            let lane = element_or(enable.test(i), from.as_slice(), i, slice[i]);
            slice[i] = lane;
            i += 1;
        }
    }

    /// The element at each index, or that lane of `or` if it is past the end.
    #[inline]
    pub fn gather_or(slice: &[T], indices: Simd<usize, N>, or: Self) -> Self
        ensures { specs.simd.Gathers N result slice.now (λ _. true) (λ i. specs.simd.get_or indices i 0) or }
    {
        let indices = indices.to_array();
        let or = or.to_array();
        let (mut to, mut i) = (or, 0);
        while i < N {
            to[i] = element_or(true, slice, indices[i], or[i]);
            i += 1;
        }
        Self::from_array(to)
    }
}

#[inline]
pub(super) fn element_or<T: Copy>(is_enabled: bool, slice: &[T], index: usize, or: T) -> T
    ensures enabled { is_enabled ≡ true → result ≡ specs.simd.get_or slice.now index or }
    ensures otherwise { is_enabled ≡ false → result ≡ or }
{
    if !is_enabled {
        return or;
    }
    if index >= slice.len() {
        return or;
    }
    slice[index]
}
