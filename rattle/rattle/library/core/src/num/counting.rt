// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The counts of bits that follow from those in `bits`, `direct` and `wide`.

macro_rules! integers {
    ($bits_of:path: $($T:ident $width:path),*) => {$(
        impl $T {
            #[inline]
            pub const fn count_zeros(self) -> u32
                ensures {
                    let bits = $width usize_bits in result + specs.bits.count_ones bits ( $bits_of bits self) ≡ bits
                }
            {
                (!self).count_ones()
            }

            #[inline]
            pub const fn leading_ones(self) -> u32
                ensures {
                    let bits = $width usize_bits in
                    specs.bits.LeadingZeros bits (specs.bit_order.complement bits ( $bits_of bits self)) result
                }
            {
                (!self).leading_zeros()
            }

            #[inline]
            pub const fn trailing_ones(self) -> u32
                ensures {
                    let bits = $width usize_bits in
                    specs.bits.TrailingZeros bits (specs.bit_order.complement bits ( $bits_of bits self)) result
                }
            {
                (!self).trailing_zeros()
            }
        }
    )*};
}

integers! {
    specs::Numbers::BitOrder::itself:
    u8 specs::Numbers::Int::Widths::of8, u16 specs::Numbers::Int::Widths::of16, u32 specs::Numbers::Int::Widths::of32,
    u64 specs::Numbers::Int::Widths::of64, u128 specs::Numbers::Int::Widths::of128, usize specs::Numbers::Int::Widths::of_word
}

integers! {
    specs::Numbers::Int::unsigned:
    i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
    i64 specs::Numbers::Int::Widths::of64, i128 specs::Numbers::Int::Widths::of128, isize specs::Numbers::Int::Widths::of_word
}
