// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moves as shuffles, which need a known type of lane, count and list of indices.

use crate::intrinsics;
use crate::simd::{LaneCount, Simd, SimdElement, SupportedLaneCount};

/// The vectors whose moves are faster as shuffles than a lane at a time.
pub(super) trait Shuffles<const K: usize>: SimdElement
where
    LaneCount<K>: SupportedLaneCount,
{
    fn reversed(vector: Simd<Self, K>) -> Simd<Self, K>
        ensures { specs.shuffles.Reverses K vector result };

    fn woven(first: Simd<Self, K>, second: Simd<Self, K>) -> (Simd<Self, K>, Simd<Self, K>)
        ensures { specs.shuffles.Weaves K first second result.0 result.1 };

    fn alternate(first: Simd<Self, K>, second: Simd<Self, K>) -> (Simd<Self, K>, Simd<Self, K>)
        ensures { specs.shuffles.Alternates K first second result.0 result.1 };

    fn stepped_left(vector: Simd<Self, K>, step: usize) -> Simd<Self, K>
        requires { specs.shuffles.IsStep K step }
        ensures { specs.shuffles.Rotates K true vector step result };

    fn stepped_right(vector: Simd<Self, K>, step: usize) -> Simd<Self, K>
        requires { specs.shuffles.IsStep K step }
        ensures { specs.shuffles.Rotates K false vector step result };
}

macro_rules! shuffles {
    ($count:literal: ; $($lists:tt)*) => {};
    (
        $count:literal: $T:ident $($others:ident)*;
        reversed $reversed:tt low $low:tt high $high:tt even $even:tt odd $odd:tt
        $($step:literal left $left:tt $same:literal right $right:tt)*
    ) => {
        impl Shuffles<$count> for $T {
            #[inline]
            fn reversed(vector: Simd<$T, $count>) -> Simd<$T, $count> {
                vector.swizzle($reversed)
            }

            #[inline]
            fn woven(first: Simd<$T, $count>, second: Simd<$T, $count>) -> (Simd<$T, $count>, Simd<$T, $count>) {
                (first.shuffle(second, $low), first.shuffle(second, $high))
            }

            #[inline]
            fn alternate(first: Simd<$T, $count>, second: Simd<$T, $count>) -> (Simd<$T, $count>, Simd<$T, $count>) {
                (first.shuffle(second, $even), first.shuffle(second, $odd))
            }

            #[inline]
            fn stepped_left(vector: Simd<$T, $count>, step: usize) -> Simd<$T, $count> {
                match step {
                    $($step => vector.swizzle($left),)*
                    _ => vector,
                }
            }

            #[inline]
            fn stepped_right(vector: Simd<$T, $count>, step: usize) -> Simd<$T, $count> {
                match step {
                    $($step => vector.swizzle($right),)*
                    _ => vector,
                }
            }
        }

        shuffles! {
            $count: $($others)*;
            reversed $reversed low $low high $high even $even odd $odd
            $($step left $left $same right $right)*
        }
    };
}

shuffles! {
    2: u64 usize i64 f64;
    reversed [1, 0]
    low [0, 2]
    high [1, 3]
    even [0, 2]
    odd [1, 3]
    1 left [1, 0]
    1 right [1, 0]
}

shuffles! {
    4: u32 u64 i32 i64 f32 f64;
    reversed [3, 2, 1, 0]
    low [0, 4, 1, 5]
    high [2, 6, 3, 7]
    even [0, 2, 4, 6]
    odd [1, 3, 5, 7]
    1 left [1, 2, 3, 0]
    1 right [3, 0, 1, 2]
    2 left [2, 3, 0, 1]
    2 right [2, 3, 0, 1]
}

shuffles! {
    8: u16 u32 i16 i32 f32;
    reversed [7, 6, 5, 4, 3, 2, 1, 0]
    low [0, 8, 1, 9, 2, 10, 3, 11]
    high [4, 12, 5, 13, 6, 14, 7, 15]
    even [0, 2, 4, 6, 8, 10, 12, 14]
    odd [1, 3, 5, 7, 9, 11, 13, 15]
    1 left [1, 2, 3, 4, 5, 6, 7, 0]
    1 right [7, 0, 1, 2, 3, 4, 5, 6]
    2 left [2, 3, 4, 5, 6, 7, 0, 1]
    2 right [6, 7, 0, 1, 2, 3, 4, 5]
    4 left [4, 5, 6, 7, 0, 1, 2, 3]
    4 right [4, 5, 6, 7, 0, 1, 2, 3]
}

shuffles! {
    16: u8 u16 i8 i16;
    reversed [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
    low [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23]
    high [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31]
    even [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]
    odd [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]
    1 left [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0]
    1 right [15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    2 left [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1]
    2 right [14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
    4 left [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3]
    4 right [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    8 left [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]
    8 right [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]
}

shuffles! {
    32: u8 i8;
    reversed [
        31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9,
        8, 7, 6, 5, 4, 3, 2, 1, 0,
    ]
    low [
        0, 32, 1, 33, 2, 34, 3, 35, 4, 36, 5, 37, 6, 38, 7, 39, 8, 40, 9, 41, 10, 42, 11, 43, 12,
        44, 13, 45, 14, 46, 15, 47,
    ]
    high [
        16, 48, 17, 49, 18, 50, 19, 51, 20, 52, 21, 53, 22, 54, 23, 55, 24, 56, 25, 57, 26, 58, 27,
        59, 28, 60, 29, 61, 30, 62, 31, 63,
    ]
    even [
        0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46,
        48, 50, 52, 54, 56, 58, 60, 62,
    ]
    odd [
        1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47,
        49, 51, 53, 55, 57, 59, 61, 63,
    ]
    1 left [
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
        26, 27, 28, 29, 30, 31, 0,
    ]
    1 right [
        31, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
        24, 25, 26, 27, 28, 29, 30,
    ]
    2 left [
        2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
        27, 28, 29, 30, 31, 0, 1,
    ]
    2 right [
        30, 31, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
        23, 24, 25, 26, 27, 28, 29,
    ]
    4 left [
        4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
        28, 29, 30, 31, 0, 1, 2, 3,
    ]
    4 right [
        28, 29, 30, 31, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
        21, 22, 23, 24, 25, 26, 27,
    ]
    8 left [
        8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
        31, 0, 1, 2, 3, 4, 5, 6, 7,
    ]
    8 right [
        24, 25, 26, 27, 28, 29, 30, 31, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
        17, 18, 19, 20, 21, 22, 23,
    ]
    16 left [
        16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 0, 1, 2, 3, 4, 5, 6, 7, 8,
        9, 10, 11, 12, 13, 14, 15,
    ]
    16 right [
        16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 0, 1, 2, 3, 4, 5, 6, 7, 8,
        9, 10, 11, 12, 13, 14, 15,
    ]
}

// ---- At a count that is known only to equal K

#[inline]
pub(crate) fn recount<T: SimdElement, const N: usize, const K: usize>(vector: Simd<T, N>) -> Simd<T, K>
where
    LaneCount<N>: SupportedLaneCount,
    LaneCount<K>: SupportedLaneCount,
    requires { N ≡ K }
    ensures { result ≡ vector }
{
    unsafe { intrinsics::transmute(vector) }
}

#[inline]
pub(super) fn reversed<T: Shuffles<K>, const N: usize, const K: usize>(vector: Simd<T, N>) -> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    LaneCount<K>: SupportedLaneCount,
    requires { N ≡ K }
    ensures { specs.shuffles.Reverses N vector result }
{
    recount::<T, K, N>(T::reversed(recount::<T, N, K>(vector)))
}

#[inline]
pub(super) fn woven<T: Shuffles<K>, const N: usize, const K: usize>(
    first: Simd<T, N>,
    second: Simd<T, N>,
) -> (Simd<T, N>, Simd<T, N>)
where
    LaneCount<N>: SupportedLaneCount,
    LaneCount<K>: SupportedLaneCount,
    requires { N ≡ K }
    ensures { specs.shuffles.Weaves N first second result.0 result.1 }
{
    let (low, high) = T::woven(recount::<T, N, K>(first), recount::<T, N, K>(second));
    (recount::<T, K, N>(low), recount::<T, K, N>(high))
}

#[inline]
pub(super) fn alternate<T: Shuffles<K>, const N: usize, const K: usize>(
    first: Simd<T, N>,
    second: Simd<T, N>,
) -> (Simd<T, N>, Simd<T, N>)
where
    LaneCount<N>: SupportedLaneCount,
    LaneCount<K>: SupportedLaneCount,
    requires { N ≡ K }
    ensures { specs.shuffles.Alternates N first second result.0 result.1 }
{
    let (even, odd) = T::alternate(recount::<T, N, K>(first), recount::<T, N, K>(second));
    (recount::<T, K, N>(even), recount::<T, K, N>(odd))
}

/// It goes the shorter way around, with a step for each power of two in the distance.
#[inline]
pub(super) fn rotated<T: Shuffles<K>, const N: usize, const K: usize>(
    vector: Simd<T, N>,
    by: usize,
    is_left: bool,
) -> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    LaneCount<K>: SupportedLaneCount,
    requires { (N ≡ K) × (N ≤ 32) × (by < N) }
    ensures { specs.shuffles.Rotates N is_left vector by result }
{
    let (by, is_left) = if by > N / 2 { (N - by, !is_left) } else { (by, is_left) };
    let (vector, by) = step_if(recount::<T, N, K>(vector), by, 16, is_left);
    let (vector, by) = step_if(vector, by, 8, is_left);
    let (vector, by) = step_if(vector, by, 4, is_left);
    let (vector, by) = step_if(vector, by, 2, is_left);
    recount::<T, K, N>(step_if(vector, by, 1, is_left).0)
}

#[inline]
fn step_if<T: Shuffles<K>, const K: usize>(
    vector: Simd<T, K>,
    by: usize,
    step: usize,
    is_left: bool,
) -> (Simd<T, K>, usize)
where
    LaneCount<K>: SupportedLaneCount,
    requires { specs.shuffles.IsPower step × (by < K) × (by < 2 * step) }
    ensures rest { (result.1 ≤ by) × (result.1 < step) }
    ensures rotates { specs.shuffles.Rotates K is_left vector (by - result.1) result.0 }
{
    if by < step {
        (vector, by)
    } else if is_left {
        (T::stepped_left(vector, step), by - step)
    } else {
        (T::stepped_right(vector, step), by - step)
    }
}
