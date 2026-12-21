// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The impls for integers.

use super::{CountedStep, Step};
use crate::intrinsics::{truncating_cast, wrapping_add, wrapping_sub};

/// `$wide` holds both a `usize` and the distance between any two values.
macro_rules! step {
    (
        $($integer:ident in $wide:ident),*:
        $compares:path, $follows:path, $precedes:path, $rises:path, $falls:path, $distance:path
    ) => {$(
        impl Step for $integer {
            ghost is_before_gives = { $compares };
            ghost follows = { $follows };
            ghost precedes = { $precedes };
            ghost rises = { $rises };
            ghost falls = { $falls };
            ghost distance = { $distance };

            #[inline]
            fn greatest() -> Self {
                $integer::MAX
            }

            #[inline]
            fn is_before(first: Self, second: Self) -> bool {
                first < second
            }

            #[inline]
            fn successor(value: Self, end: Self) -> Option<Self> {
                if value < end { Some(value + 1) } else { None }
            }

            #[inline]
            fn predecessor(value: Self, start: Self) -> Option<Self> {
                if start < value { Some(value - 1) } else { None }
            }

            #[inline]
            fn forward(value: Self, end: Self, count: usize) -> (Self, usize) {
                if end <= value {
                    return (value, 0);
                }
                let room: $wide = wrapping_sub(truncating_cast(end), truncating_cast(value));
                if room <= truncating_cast(count) {
                    return (end, truncating_cast(room));
                }
                (wrapping_add(value, truncating_cast(count)), count)
            }

            #[inline]
            fn backward(value: Self, start: Self, count: usize) -> (Self, usize) {
                if value <= start {
                    return (value, 0);
                }
                let room: $wide = wrapping_sub(truncating_cast(value), truncating_cast(start));
                if room <= truncating_cast(count) {
                    return (start, truncating_cast(room));
                }
                (wrapping_sub(value, truncating_cast(count)), count)
            }
        }
    )*};
}

step! {
    u8 in usize, u16 in usize, u32 in usize, u64 in u64, u128 in u128, usize in usize:
    specs::Traits::Iterator::Compares, specs::Traits::Iterator::Follows, specs::Traits::Iterator::Precedes,
    specs::Traits::Iterator::Rises, specs::Traits::Iterator::Falls,
    specs::Traits::Iterator::Remaining::unsigned_distance
}

step! {
    i8 in usize, i16 in usize, i32 in usize, i64 in u64, i128 in u128, isize in usize:
    specs::Traits::Iterator::ComparesSigned, specs::Traits::Iterator::FollowsSigned, specs::Traits::Iterator::PrecedesSigned,
    specs::Traits::Iterator::RisesSigned, specs::Traits::Iterator::FallsSigned,
    specs::Traits::Iterator::Remaining::signed_distance
}

macro_rules! counted_step {
    ($($integer:ident)*: $counts:path) => {$(
        impl CountedStep for $integer {
            ghost steps_between_gives = { $counts };

            #[inline]
            fn steps_between(start: Self, end: Self) -> usize {
                if end <= start {
                    return 0;
                }
                wrapping_sub(truncating_cast(end), truncating_cast(start))
            }
        }
    )*};
}

counted_step!(u8 u16 u32 usize: specs::Traits::Iterator::Counts);
counted_step!(i8 i16 i32 isize: specs::Traits::Iterator::CountsSigned);
