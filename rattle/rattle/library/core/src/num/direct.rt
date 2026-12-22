// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods that are one operation of MIR, for integers of up to 64 bits.

use crate::intrinsics::{self, truncating_cast};

// The other unsigned types have these in `bits`.
impl usize {
    #[inline]
    pub const fn count_ones(self) -> u32
        ensures { (result ≡ specs.bits.count_ones usize_bits self) × result ≤ usize_bits }
    {
        truncating_cast(intrinsics::count_ones(self))
    }

    #[inline]
    pub const fn leading_zeros(self) -> u32
        ensures { specs.bits.LeadingZeros usize_bits self result }
    {
        truncating_cast(intrinsics::leading_zeros(self))
    }

    #[inline]
    pub const fn trailing_zeros(self) -> u32
        ensures { specs.bits.TrailingZeros usize_bits self result }
    {
        truncating_cast(intrinsics::trailing_zeros(self))
    }

    #[inline]
    pub const fn rotate_left(self, amount: u32) -> usize
        ensures { result ≡ specs.bits.rotate_left usize_bits self amount }
    {
        intrinsics::rotate_left(self, amount)
    }

    #[inline]
    pub const fn rotate_right(self, amount: u32) -> usize
        ensures { result ≡ specs.bits.rotate_right usize_bits self amount }
    {
        intrinsics::rotate_right(self, amount)
    }

    #[inline]
    pub const fn swap_bytes(self) -> usize
        ensures { specs.bit_order.SwapsBytes (usize_bits / 8) self result }
    {
        intrinsics::swap_bytes(self)
    }
}

macro_rules! signed {
    ($($T:ident $width:path),*) => {$(
        impl $T {
            // ---- Counting bits

            #[inline]
            pub const fn count_ones(self) -> u32
                ensures {
                    let bits = $width usize_bits in
                    (result ≡ specs.bits.count_ones bits (specs.int.unsigned bits self)) × result ≤ bits
                }
            {
                truncating_cast(intrinsics::count_ones(self))
            }

            #[inline]
            pub const fn leading_zeros(self) -> u32
                ensures {
                    let bits = $width usize_bits in specs.bits.LeadingZeros bits (specs.int.unsigned bits self) result
                }
            {
                truncating_cast(intrinsics::leading_zeros(self))
            }

            #[inline]
            pub const fn trailing_zeros(self) -> u32
                ensures {
                    let bits = $width usize_bits in specs.bits.TrailingZeros bits (specs.int.unsigned bits self) result
                }
            {
                truncating_cast(intrinsics::trailing_zeros(self))
            }

            // ---- Moving bits

            #[inline]
            pub const fn rotate_left(self, amount: u32) -> $T
                ensures {
                    let bits = $width usize_bits in
                    result ≡ specs.int.signed bits (specs.bits.rotate_left bits (specs.int.unsigned bits self) amount)
                }
            {
                intrinsics::rotate_left(self, amount)
            }

            #[inline]
            pub const fn rotate_right(self, amount: u32) -> $T
                ensures {
                    let bits = $width usize_bits in
                    result ≡ specs.int.signed bits (specs.bits.rotate_right bits (specs.int.unsigned bits self) amount)
                }
            {
                intrinsics::rotate_right(self, amount)
            }

            #[inline]
            pub const fn swap_bytes(self) -> $T
                ensures {
                    let bits = $width usize_bits in
                    specs.bit_order.SwapsBytes (bits / 8) (specs.int.unsigned bits self) (specs.int.unsigned bits result)
                }
            {
                intrinsics::swap_bytes(self)
            }
        }
    )*};
}

signed! {
    i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
    i64 specs::Numbers::Int::Widths::of64, isize specs::Numbers::Int::Widths::of_word
}

macro_rules! reverse_bits {
    ($bits_of:path: $($T:ident $width:path),*) => {$(
        impl $T {
            #[inline]
            pub const fn reverse_bits(self) -> $T
                ensures {
                    let bits = $width usize_bits in
                    specs.bit_order.ReversesBits bits ( $bits_of bits self) ( $bits_of bits result)
                }
            {
                intrinsics::reverse_bits(self)
            }
        }
    )*};
}

reverse_bits! {
    specs::Numbers::BitOrder::itself:
    u8 specs::Numbers::Int::Widths::of8, u16 specs::Numbers::Int::Widths::of16, u32 specs::Numbers::Int::Widths::of32,
    u64 specs::Numbers::Int::Widths::of64, usize specs::Numbers::Int::Widths::of_word
}

reverse_bits! {
    specs::Numbers::Int::unsigned:
    i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
    i64 specs::Numbers::Int::Widths::of64, isize specs::Numbers::Int::Widths::of_word
}
