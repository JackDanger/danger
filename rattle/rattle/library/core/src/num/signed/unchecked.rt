// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations whose caller shows that they don't overflow.

macro_rules! unchecked {
    ($($T:ident $width:path),*) => {$(
        impl $T {
            #[inline]
            pub const unsafe fn unchecked_add(self, other: $T) -> $T
                requires { specs.int.Fits ( $width usize_bits) (self +ℤ other) }
                ensures { result ≡ self +ℤ other }
            {
                self + other
            }

            #[inline]
            pub const unsafe fn unchecked_sub(self, other: $T) -> $T
                requires { specs.int.Fits ( $width usize_bits) (self -ℤ other) }
                ensures { result ≡ self -ℤ other }
            {
                self - other
            }

            #[inline]
            pub const unsafe fn unchecked_mul(self, other: $T) -> $T
                requires { specs.int.Fits ( $width usize_bits) (self *ℤ other) }
                ensures { result ≡ self *ℤ other }
            {
                self * other
            }

            #[inline]
            pub const unsafe fn unchecked_neg(self) -> $T
                requires { specs.int.Fits ( $width usize_bits) (specs.int.negated self) }
                ensures { result ≡ specs.int.negated self }
            {
                -self
            }

            #[inline]
            pub const unsafe fn unchecked_shl(self, amount: u32) -> $T
                requires { amount < ( $width usize_bits) }
                ensures { result ≡ specs.int.shifted_left ( $width usize_bits) self amount }
            {
                self << amount
            }

            #[inline]
            pub const unsafe fn unchecked_shr(self, amount: u32) -> $T
                requires { amount < ( $width usize_bits) }
                ensures { result ≡ specs.int.shifted_right self amount }
            {
                self >> amount
            }
        }
    )*};
}

unchecked! {
    i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
    i64 specs::Numbers::Int::Widths::of64, i128 specs::Numbers::Int::Widths::of128, isize specs::Numbers::Int::Widths::of_word
}
