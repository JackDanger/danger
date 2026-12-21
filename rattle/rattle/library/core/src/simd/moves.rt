// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moving lanes within and between vectors.

use crate::simd::memory::element_or;
use crate::simd::{LaneCount, Lanes, Simd, SupportedLaneCount};

/// The lanes at these indices, of one vector or of two laid end to end. It panics at an index past them.
#[macro_export]
macro_rules! simd_swizzle {
    ($vector:expr, $indices:expr $(,)?) => {
        $crate::simd::Simd::swizzle($vector, $indices)
    };
    ($first:expr, $second:expr, $indices:expr $(,)?) => {
        $crate::simd::Simd::shuffle($first, $second, $indices)
    };
}

impl<T: Lanes<N>, const N: usize> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[inline]
    pub fn reverse(self) -> Self
        ensures { specs.simd.Picks N result self λ i. N - 1 - i }
    {
        if let Some(reversed) = T::reverse_lanes(self) {
            return reversed;
        }
        let from = self.to_array();
        let (mut to, mut i) = (from, 0);
        while i < N {
            to[i] = from[N - 1 - i];
            i += 1;
        }
        Self::from_array(to)
    }

    /// Lane `OFFSET % N` becomes the first.
    #[inline]
    pub fn rotate_elements_left<const OFFSET: usize>(self) -> Self
        ensures { specs.simd.Picks N result (self ++ self) λ i. OFFSET % N + i }
        panics_only_if { N ≡ 0 ⊎ 64 < N }
    {
        expect_count::<N>();
        match T::rotate_lanes(self, OFFSET % N, true) {
            Some(rotated) => rotated,
            None => self.slid(self, OFFSET % N),
        }
    }

    /// The first lane becomes lane `OFFSET % N`.
    #[inline]
    pub fn rotate_elements_right<const OFFSET: usize>(self) -> Self
        ensures { specs.simd.Picks N result (self ++ self) λ i. N - OFFSET % N + i }
        panics_only_if { N ≡ 0 ⊎ 64 < N }
    {
        expect_count::<N>();
        match T::rotate_lanes(self, OFFSET % N, false) {
            Some(rotated) => rotated,
            None => self.slid(self, N - OFFSET % N),
        }
    }

    /// Takes a lane from each in turn, and gives the first `N` of those and then the rest.
    #[inline]
    pub fn interleave(self, other: Self) -> (Self, Self)
        ensures low { specs.simd.Picks N result.0 (self ++ other) (specs.simd.in_turn N) }
        ensures high { specs.simd.Picks N result.1 (self ++ other) λ i. specs.simd.in_turn N (N + i) }
        panics_only_if { N ≡ 0 ⊎ 64 < N }
    {
        expect_count::<N>();
        match T::interleave_lanes(self, other) {
            Some(both) => both,
            None => (self.woven(other, 0), self.woven(other, N)),
        }
    }

    /// Undoes `interleave`. It gives the even lanes of both, and then the odd ones.
    #[inline]
    pub fn deinterleave(self, other: Self) -> (Self, Self)
        ensures even { specs.simd.Picks N result.0 (self ++ other) λ i. 2 * i }
        ensures odd { specs.simd.Picks N result.1 (self ++ other) λ i. 2 * i + 1 }
        panics_only_if { N ≡ 0 ⊎ 64 < N }
    {
        expect_count::<N>();
        match T::deinterleave_lanes(self, other) {
            Some(both) => both,
            None => (self.alternate(other, 0), self.alternate(other, 1)),
        }
    }

    /// Keeps the first `M` lanes, and fills any more with `value`.
    #[inline]
    pub fn resize<const M: usize>(self, value: T) -> Simd<T, M>
    where
        T: Lanes<M>,
        LaneCount<M>: SupportedLaneCount,
        ensures { specs.simd.HasLanes M result λ i. specs.simd.get_or self i value }
    {
        let from = self.to_array();
        let (mut to, mut i) = ([value; M], 0);
        while i < M {
            to[i] = element_or(true, from.as_slice(), i, value);
            i += 1;
        }
        Simd::from_array(to)
    }

    /// The lanes at these indices. It panics at one that is past the end.
    #[inline]
    pub fn swizzle<const M: usize>(self, indices: [usize; M]) -> Simd<T, M>
    where
        T: Lanes<M>,
        LaneCount<M>: SupportedLaneCount,
        ensures { specs.simd.Picks M result self λ i. specs.simd.get_or indices i 0 }
        panics_only_if { N ≡ 0 ⊎ 64 < N ⊎ (specs.simd.are_below N indices ≡ false) }
    {
        expect_count::<N>();
        let from = self.to_array();
        let (mut to, mut i) = ([from[0]; M], 0);
        while i < M {
            let index = indices[i];
            if index >= N {
                abort();
            }
            to[i] = from[index];
            i += 1;
        }
        Simd::from_array(to)
    }

    /// `swizzle`, where an index counts this vector's lanes, and then the other's.
    #[inline]
    pub fn shuffle<const M: usize>(self, other: Self, indices: [usize; M]) -> Simd<T, M>
    where
        T: Lanes<M>,
        LaneCount<M>: SupportedLaneCount,
        ensures { specs.simd.Picks M result (self ++ other) λ i. specs.simd.get_or indices i 0 }
        panics_only_if { N ≡ 0 ⊎ 64 < N ⊎ (specs.simd.are_below (2 * N) indices ≡ false) }
    {
        expect_count::<N>();
        let (first, second) = (self.to_array(), other.to_array());
        let (mut to, mut i) = ([first[0]; M], 0);
        while i < M {
            let index = indices[i];
            if index >= 2 * N {
                abort();
            }
            to[i] = in_pair(&first, &second, index);
            i += 1;
        }
        Simd::from_array(to)
    }

    #[inline]
    fn slid(self, other: Self, start: usize) -> Self
        requires { (N ≤ 64) × (start ≤ N) }
        ensures { specs.simd.Picks N result (self ++ other) λ i. start + i }
    {
        let (first, second) = (self.to_array(), other.to_array());
        let (mut to, mut i) = (first, 0);
        while i < N {
            to[i] = in_pair(&first, &second, start + i);
            i += 1;
        }
        Self::from_array(to)
    }

    #[inline]
    fn woven(self, other: Self, start: usize) -> Self
        requires { (N ≤ 64) × (start ≤ N) }
        ensures { specs.simd.Picks N result (self ++ other) λ i. specs.simd.in_turn N (start + i) }
    {
        let (first, second) = (self.to_array(), other.to_array());
        let (mut to, mut i) = (first, 0);
        while i < N {
            to[i] = in_pair(&first, &second, in_turn::<N>(start + i));
            i += 1;
        }
        Self::from_array(to)
    }

    #[inline]
    fn alternate(self, other: Self, start: usize) -> Self
        requires { (N ≤ 64) × (start ≤ 1) }
        ensures { specs.simd.Picks N result (self ++ other) λ i. 2 * i + start }
    {
        let (first, second) = (self.to_array(), other.to_array());
        let (mut to, mut i) = (first, 0);
        while i < N {
            to[i] = in_pair(&first, &second, 2 * i + start);
            i += 1;
        }
        Self::from_array(to)
    }
}

/// No other count is supported, but a proof can't tell that from the bound.
#[inline]
fn expect_count<const N: usize>()
    ensures { (0 < N) × (N ≤ 64) }
    panics_only_if { N ≡ 0 ⊎ 64 < N }
{
    if N == 0 || N > 64 {
        abort();
    }
}

#[inline]
fn in_pair<T: Copy, const N: usize>(first: &[T; N], second: &[T; N], index: usize) -> T
    requires { index < 2 * N }
    ensures { specs.simd.get_elem? (first.now ++ second.now) index ≡ Some result }
{
    if index < N {
        return first[index];
    }
    second[index - N]
}

#[inline]
fn in_turn<const N: usize>(turn: usize) -> usize
    requires { (N ≤ 64) × (turn < 2 * N) }
    ensures { (result ≡ specs.simd.in_turn N turn) × (result < 2 * N) }
{
    if turn % 2 == 0 {
        return turn / 2;
    }
    N + turn / 2
}
