// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations whose caller shows that they don't overflow.

macro_rules! unchecked {
    ($($T:ident $width:path),*) => {$(
        impl $T {
            #[inline]
            pub const unsafe fn unchecked_add(self, other: $T) -> $T
                requires { self + other < 2 ^ ( $width usize_bits) }
                ensures { result ≡ self + other }
            {
                self + other
            }

            #[inline]
            pub const unsafe fn unchecked_sub(self, other: $T) -> $T
                requires { other ≤ self }
                ensures { result ≡ self - other }
            {
                self - other
            }

            #[inline]
            pub const unsafe fn unchecked_mul(self, other: $T) -> $T
                requires { self * other < 2 ^ ( $width usize_bits) }
                ensures { result ≡ self * other }
            {
                self * other
            }

            #[inline]
            pub const unsafe fn unchecked_shl(self, amount: u32) -> $T
                requires { amount < ( $width usize_bits) }
                ensures { result ≡ (self * 2 ^ amount) % 2 ^ ( $width usize_bits) }
            {
                self << amount
            }

            #[inline]
            pub const unsafe fn unchecked_shr(self, amount: u32) -> $T
                requires { amount < ( $width usize_bits) }
                ensures { result ≡ self / 2 ^ amount }
            {
                self >> amount
            }
        }
    )*};
}

unchecked! {
    u8 specs::Numbers::Int::Widths::of8, u16 specs::Numbers::Int::Widths::of16, u32 specs::Numbers::Int::Widths::of32,
    u64 specs::Numbers::Int::Widths::of64, u128 specs::Numbers::Int::Widths::of128, usize specs::Numbers::Int::Widths::of_word
}
