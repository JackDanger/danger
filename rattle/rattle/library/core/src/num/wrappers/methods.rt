// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of `Saturating` and `Wrapping`, each of which is its integer's.

use super::{Saturating, Wrapping};
use crate::ops::Neg;

macro_rules! integers {
    ($bits_of:path, $of_bits:path: $($T:ident $width:path);*) => {$(
        impl Saturating<$T> {
            pub const MIN: Self = Saturating($T::MIN);
            pub const MAX: Self = Saturating($T::MAX);
            pub const BITS: u32 = $T::BITS;

            // ---- Counting bits

            #[inline]
            pub const fn count_ones(self) -> u32
                ensures {
                    let bits = $width usize_bits in
                    (result ≡ specs.bits.count_ones bits ( $bits_of bits self.field-0)) × result ≤ bits
                }
            {
                self.0.count_ones()
            }

            #[inline]
            pub const fn count_zeros(self) -> u32
                ensures {
                    let bits = $width usize_bits in
                    result + specs.bits.count_ones bits ( $bits_of bits self.field-0) ≡ bits
                }
            {
                self.0.count_zeros()
            }

            #[inline]
            pub const fn leading_zeros(self) -> u32
                ensures {
                    let bits = $width usize_bits in
                    specs.bits.LeadingZeros bits ( $bits_of bits self.field-0) result
                }
            {
                self.0.leading_zeros()
            }

            #[inline]
            pub const fn trailing_zeros(self) -> u32
                ensures {
                    let bits = $width usize_bits in
                    specs.bits.TrailingZeros bits ( $bits_of bits self.field-0) result
                }
            {
                self.0.trailing_zeros()
            }

            // ---- Moving bits

            #[inline]
            pub const fn rotate_left(self, amount: u32) -> Self
                ensures {
                    let bits = $width usize_bits in
                    result.field-0 ≡ $of_bits bits (specs.bits.rotate_left bits ( $bits_of bits self.field-0) amount)
                }
            {
                Saturating(self.0.rotate_left(amount))
            }

            #[inline]
            pub const fn rotate_right(self, amount: u32) -> Self
                ensures {
                    let bits = $width usize_bits in
                    result.field-0 ≡ $of_bits bits (specs.bits.rotate_right bits ( $bits_of bits self.field-0) amount)
                }
            {
                Saturating(self.0.rotate_right(amount))
            }

            #[inline]
            pub const fn reverse_bits(self) -> Self
                ensures {
                    let bits = $width usize_bits in
                    specs.bit_order.ReversesBits bits ( $bits_of bits self.field-0) ( $bits_of bits result.field-0)
                }
            {
                Saturating(self.0.reverse_bits())
            }

            #[inline]
            pub const fn swap_bytes(self) -> Self
                ensures {
                    let bits = $width usize_bits in
                    specs.bit_order.SwapsBytes (bits / 8) ( $bits_of bits self.field-0) ( $bits_of bits result.field-0)
                }
            {
                Saturating(self.0.swap_bytes())
            }

            #[inline]
            pub const fn to_be(self) -> Self
                ensures {
                    let bits = $width usize_bits in
                    specs.bit_order.SwapsBytes (bits / 8) ( $bits_of bits self.field-0) ( $bits_of bits result.field-0)
                }
            {
                Saturating(self.0.to_be())
            }

            #[inline]
            pub const fn from_be(value: Self) -> Self
                ensures {
                    let bits = $width usize_bits in
                    specs.bit_order.SwapsBytes (bits / 8) ( $bits_of bits value.field-0) ( $bits_of bits result.field-0)
                }
            {
                Saturating($T::from_be(value.0))
            }

            #[inline]
            pub const fn to_le(self) -> Self
                ensures { result ≡ self }
            {
                Saturating(self.0.to_le())
            }

            #[inline]
            pub const fn from_le(value: Self) -> Self
                ensures { result ≡ value }
            {
                Saturating($T::from_le(value.0))
            }
        }

        impl Wrapping<$T> {
            #[inline]
            pub const fn reverse_bits(self) -> Self
                ensures {
                    let bits = $width usize_bits in
                    specs.bit_order.ReversesBits bits ( $bits_of bits self.field-0) ( $bits_of bits result.field-0)
                }
            {
                Wrapping(self.0.reverse_bits())
            }
        }
    )*};
}

integers! {
    specs::Numbers::BitOrder::itself, specs::Numbers::BitOrder::itself:
    u8 specs::Numbers::Int::Widths::of8; u16 specs::Numbers::Int::Widths::of16;
    u32 specs::Numbers::Int::Widths::of32; u64 specs::Numbers::Int::Widths::of64;
    u128 specs::Numbers::Int::Widths::of128; usize specs::Numbers::Int::Widths::of_word
}

integers! {
    specs::Numbers::Int::unsigned, specs::Numbers::Int::signed:
    i8 specs::Numbers::Int::Widths::of8; i16 specs::Numbers::Int::Widths::of16;
    i32 specs::Numbers::Int::Widths::of32; i64 specs::Numbers::Int::Widths::of64;
    i128 specs::Numbers::Int::Widths::of128; isize specs::Numbers::Int::Widths::of_word
}

macro_rules! unsigned {
    ($($T:ident $at:path),*) => {$(
        impl Saturating<$T> {
            #[inline]
            pub const fn pow(self, exponent: u32) -> Self
                ensures { $at usize_bits λ bits. result.field-0 ≡ min (self.field-0 ^ exponent) (2 ^ bits - 1) }
            {
                Saturating(self.0.saturating_pow(exponent))
            }

            #[inline]
            pub const fn is_power_of_two(self) -> bool
                ensures { specs.int.TrueIf result (specs.unsigned.IsPowerOfTwo self.field-0) }
            {
                self.0.is_power_of_two()
            }
        }
    )*};
}

unsigned! {
    u8 specs::Numbers::Int::At8, u16 specs::Numbers::Int::At16, u32 specs::Numbers::Int::At32,
    u64 specs::Numbers::Int::At64, u128 specs::Numbers::Int::At128, usize specs::Numbers::Int::AtWord
}

macro_rules! signed {
    ($($T:ident $at:path),*) => {$(
        impl Saturating<$T> {
            #[inline]
            pub const fn pow(self, exponent: u32) -> Self
                ensures {
                    $at usize_bits λ bits.
                    result.field-0 ≡ specs.int.saturated bits (specs.int.power self.field-0 exponent)
                }
            {
                Saturating(self.0.saturating_pow(exponent))
            }

            #[inline]
            pub const fn abs(self) -> Self
                ensures {
                    $at usize_bits λ bits.
                    result.field-0 ≡ specs.int.saturated bits (pos (specs.int.magnitude self.field-0))
                }
            {
                Saturating(self.0.saturating_abs())
            }

            #[inline]
            pub const fn signum(self) -> Self
                ensures { result.field-0 ≡ specs.int.signum self.field-0 }
            {
                Saturating(self.0.signum())
            }

            #[inline]
            pub const fn is_positive(self) -> bool
                ensures { result ≡ specs.int.is_below (pos 0) self.field-0 }
            {
                self.0.is_positive()
            }

            #[inline]
            pub const fn is_negative(self) -> bool
                ensures { result ≡ specs.int.is_below self.field-0 (pos 0) }
            {
                self.0.is_negative()
            }
        }

        impl Neg for Saturating<$T> {
            type Output = Self;

            ghost gives = {
                λ a result. $at usize_bits λ bits. result.field-0 ≡ specs.int.saturated bits (specs.int.negated a.field-0)
            };

            #[inline]
            fn neg(self) -> Self {
                Saturating(self.0.saturating_neg())
            }
        }
    )*};
}

signed! {
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32,
    i64 specs::Numbers::Int::At64, i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}
