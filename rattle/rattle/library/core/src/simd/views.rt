// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Borrowing a vector's lanes.

use crate::intrinsics;
use crate::ops::{Index, IndexMut};
use crate::simd::{LaneCount, Simd, SimdElement, SupportedLaneCount};
use crate::slice::{checked_index, checked_index_mut};

impl<T: SimdElement, const N: usize> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[inline]
    pub fn as_array(&self) -> &[T; N]
        ensures { result.now ≡ self.now }
    {
        unsafe { intrinsics::retype(self) }
    }

    #[inline]
    pub fn as_mut_array(&mut self) -> &mut [T; N]
        ensures value { result.old ≡ self.old }
        ensures writes_back { self.new ≡ result.new }
    {
        unsafe { intrinsics::retype(self) }
    }
}

impl<T: SimdElement, const N: usize> Index<usize> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    type Output = T;

    ghost index_gives = { λ lanes i found. specs.simd.get_elem? lanes i ≡ Some found };

    #[inline]
    fn index(&self, index: usize) -> &T
        total_if { ⊤ }
        panics_only_if { N ≤ index }
    {
        checked_index(self.as_array(), index)
    }
}

impl<T: SimdElement, const N: usize> IndexMut<usize> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    ghost index_mut_gives = {
        λ lanes i found last after.
          (specs.simd.get_elem? lanes i ≡ Some found) × (after ≡ specs.simd.set lanes i last)
    };

    #[inline]
    fn index_mut(&mut self, index: usize) -> &mut T
        total_if { ⊤ }
        panics_only_if { N ≤ index }
    {
        checked_index_mut(self.as_mut_array(), index)
    }
}
