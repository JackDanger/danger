// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `LooseOrd`'s `min`, `max` and `clamp` have no contracts, so an integer has its own in the dialect.

use crate::intrinsics;

impl u8 {
    #[inline]
    pub fn min(self, other: u8) -> u8
        ensures { result ≡ specs.cmp.least specs.cmp.nat_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: u8) -> u8
        ensures { result ≡ specs.cmp.greatest specs.cmp.nat_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

impl u16 {
    #[inline]
    pub fn min(self, other: u16) -> u16
        ensures { result ≡ specs.cmp.least specs.cmp.nat_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: u16) -> u16
        ensures { result ≡ specs.cmp.greatest specs.cmp.nat_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

impl u32 {
    #[inline]
    pub fn min(self, other: u32) -> u32
        ensures { result ≡ specs.cmp.least specs.cmp.nat_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: u32) -> u32
        ensures { result ≡ specs.cmp.greatest specs.cmp.nat_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

impl u64 {
    #[inline]
    pub fn min(self, other: u64) -> u64
        ensures { result ≡ specs.cmp.least specs.cmp.nat_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: u64) -> u64
        ensures { result ≡ specs.cmp.greatest specs.cmp.nat_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

impl u128 {
    #[inline]
    pub fn min(self, other: u128) -> u128
        ensures { result ≡ specs.cmp.least specs.cmp.nat_cmp self other }
    {
        Ord::min(self, other)
    }

    #[inline]
    pub fn max(self, other: u128) -> u128
        ensures { result ≡ specs.cmp.greatest specs.cmp.nat_cmp self other }
    {
        Ord::max(self, other)
    }
}

impl usize {
    #[inline]
    pub fn min(self, other: usize) -> usize
        ensures { result ≡ specs.cmp.least specs.cmp.nat_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: usize) -> usize
        ensures { result ≡ specs.cmp.greatest specs.cmp.nat_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

impl i8 {
    #[inline]
    pub fn min(self, other: i8) -> i8
        ensures { result ≡ specs.cmp.least specs.cmp.int_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: i8) -> i8
        ensures { result ≡ specs.cmp.greatest specs.cmp.int_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

impl i16 {
    #[inline]
    pub fn min(self, other: i16) -> i16
        ensures { result ≡ specs.cmp.least specs.cmp.int_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: i16) -> i16
        ensures { result ≡ specs.cmp.greatest specs.cmp.int_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

impl i32 {
    #[inline]
    pub fn min(self, other: i32) -> i32
        ensures { result ≡ specs.cmp.least specs.cmp.int_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: i32) -> i32
        ensures { result ≡ specs.cmp.greatest specs.cmp.int_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

impl i64 {
    #[inline]
    pub fn min(self, other: i64) -> i64
        ensures { result ≡ specs.cmp.least specs.cmp.int_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: i64) -> i64
        ensures { result ≡ specs.cmp.greatest specs.cmp.int_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

impl i128 {
    #[inline]
    pub fn min(self, other: i128) -> i128
        ensures { result ≡ specs.cmp.least specs.cmp.int_cmp self other }
    {
        Ord::min(self, other)
    }

    #[inline]
    pub fn max(self, other: i128) -> i128
        ensures { result ≡ specs.cmp.greatest specs.cmp.int_cmp self other }
    {
        Ord::max(self, other)
    }
}

impl isize {
    #[inline]
    pub fn min(self, other: isize) -> isize
        ensures { result ≡ specs.cmp.least specs.cmp.int_cmp self other }
    {
        intrinsics::min(self, other)
    }

    #[inline]
    pub fn max(self, other: isize) -> isize
        ensures { result ≡ specs.cmp.greatest specs.cmp.int_cmp self other }
    {
        intrinsics::max(self, other)
    }
}

macro_rules! clamp {
    ($cmp:path, $min:path, $max:path: $($T:ident)*) => {$(
        impl $T {
            #[inline]
            pub fn clamp(self, least: $T, greatest: $T) -> $T
                ensures value { result ≡ specs.cmp.clamped (λ x y. Some ($cmp x y)) self least greatest }
                ensures ordered { ¬ ($cmp least greatest ≡ specs.cmp.Greater) }
                panics_only_if { $cmp least greatest ≡ specs.cmp.Greater }
            {
                if least > greatest {
                    // This panics.
                    return Ord::clamp(self, least, greatest);
                }
                $min($max(self, least), greatest)
            }
        }
    )*};
}

clamp!(specs::Traits::Cmp::nat_cmp, intrinsics::min, intrinsics::max: u8 u16 u32 u64 usize);
clamp!(specs::Traits::Cmp::int_cmp, intrinsics::min, intrinsics::max: i8 i16 i32 i64 isize);
clamp!(specs::Traits::Cmp::nat_cmp, Ord::min, Ord::max: u128);
clamp!(specs::Traits::Cmp::int_cmp, Ord::min, Ord::max: i128);
