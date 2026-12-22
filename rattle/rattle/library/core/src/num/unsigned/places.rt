// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The place of the highest bit that is set.

use crate::intrinsics;

macro_rules! highest_place {
    ($($T:ident $width:expr;)*) => {$(
        impl $T {
            #[inline]
            pub(crate) const fn highest_place(self) -> u32
                requires { 0 < self }
                ensures { (2 ^ result ≤ self) × (self < 2 ^ result * 2) }
            {
                let (bits, zeros): (u32, $T) = ($width, intrinsics::leading_zeros(self));
                bits - 1 - zeros as u32
            }
        }
    )*};
}

highest_place! {
    u8 8;
    u16 16;
    u32 32;
    u64 64;
    usize if !0usize == 0xffff_ffff { 32 } else { 64 };
}

impl u128 {
    #[inline]
    pub(crate) const fn highest_place(self) -> u32
        requires { 0 < self }
        ensures { (2 ^ result ≤ self) × (self < 2 ^ result * 2) }
    {
        let high = (self >> 64) as u64;
        if high == 0 { (self as u64).highest_place() } else { high.highest_place() + 64 }
    }
}
