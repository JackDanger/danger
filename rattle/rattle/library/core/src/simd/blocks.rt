// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs of neighboring lanes.

use crate::simd::bytes::put;
use crate::simd::{LaneCount, Lanes, Simd, SupportedLaneCount};
use crate::slice::{chunk_at_mut, read_array};

impl<T: Lanes<N>, const N: usize> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    /// `from_slice` with no test of the length.
    #[inline]
    pub unsafe fn from_slice_unchecked(slice: &[T]) -> Self
        requires { N ≤ length slice.now }
        ensures { result ≡ take N slice.now }
    {
        T::from_array(read_array(slice.split_at(N).0))
    }

    /// `copy_to_slice` with no test of the length.
    #[inline]
    pub unsafe fn copy_to_slice_unchecked(self, slice: &mut [T])
        requires { N ≤ length slice.old }
        ensures { slice.new ≡ self ++ drop N slice.old }
    {
        *chunk_at_mut(slice, 0) = T::to_array(self);
    }

    /// The `LEN` lanes from `START` on. It panics if the vector ends before them.
    #[inline]
    pub fn extract<const START: usize, const LEN: usize>(self) -> Simd<T, LEN>
    where
        T: Lanes<LEN>,
        LaneCount<LEN>: SupportedLaneCount,
        ensures { result ≡ take LEN (drop START self) }
        panics_only_if { N < START + LEN }
    {
        if START > N {
            abort();
        }
        Simd::from_slice(self.to_array().as_slice().split_at(START).1)
    }
}

impl<const N: usize> Simd<u8, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    /// `swizzle_dyn` in each block of `K` lanes by itself. It panics if `K` is more than `N`.
    #[inline]
    pub fn swizzle_dyn_within<const K: usize>(self, indices: Self) -> Self
    where
        LaneCount<K>: SupportedLaneCount,
        ensures { specs.simd_lanes.SwizzlesBlocks K (N / K) self indices result }
        panics_only_if { K ≡ 0 ⊎ N % K ≢ 0 }
    {
        if K == 0 || N % K != 0 {
            abort();
        }

        let (table, order) = (self.to_array(), indices.to_array());
        let (mut picked, mut i) = (table, 0);
        while i < N / K {
            let start = block_start::<N, K>(i);
            let block = Simd::<u8, K>::from_slice(table.as_slice().split_at(start).1);
            let own = block.swizzle_dyn(Simd::from_slice(order.as_slice().split_at(start).1));
            put(picked.as_mut_slice(), start, own.to_array());
            i += 1;
        }
        Self::from_array(picked)
    }
}

#[inline]
fn block_start<const N: usize, const K: usize>(block: usize) -> usize
    requires { (0 < K) × (block < N / K) }
    ensures { (result ≡ K * block) × (result + K ≤ N) }
{
    K * block
}
