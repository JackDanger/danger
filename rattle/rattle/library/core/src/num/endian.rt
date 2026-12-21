// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The target's own order of bytes. Every target that has a backend puts the least significant first.

macro_rules! integers {
    ($bits_of:path: $($T:ident $bytes:literal $width:path),*) => {$(
        impl $T {
            #[inline]
            pub const fn to_ne_bytes(self) -> [u8; $bytes]
                ensures { result ≡ specs.bits.little_endian $bytes ( $bits_of ( $width usize_bits) self) }
            {
                self.to_le_bytes()
            }

            #[inline]
            pub const fn to_le(self) -> $T
                ensures { result ≡ self }
            {
                self
            }

            #[inline]
            pub const fn from_le(value: $T) -> $T
                ensures { result ≡ value }
            {
                value
            }

            #[inline]
            pub const fn to_be(self) -> $T
                ensures {
                    let bits = $width usize_bits in
                    specs.bit_order.SwapsBytes (bits / 8) ( $bits_of bits self) ( $bits_of bits result)
                }
            {
                self.swap_bytes()
            }

            #[inline]
            pub const fn from_be(value: $T) -> $T
                ensures {
                    let bits = $width usize_bits in
                    specs.bit_order.SwapsBytes (bits / 8) ( $bits_of bits value) ( $bits_of bits result)
                }
            {
                value.swap_bytes()
            }
        }
    )*};
}

integers! {
    specs::Numbers::BitOrder::itself:
    u8 1 specs::Numbers::Int::Widths::of8, u16 2 specs::Numbers::Int::Widths::of16, u32 4 specs::Numbers::Int::Widths::of32,
    u64 8 specs::Numbers::Int::Widths::of64, u128 16 specs::Numbers::Int::Widths::of128, usize 8 specs::Numbers::Int::Widths::of_word
}

integers! {
    specs::Numbers::Int::unsigned:
    i8 1 specs::Numbers::Int::Widths::of8, i16 2 specs::Numbers::Int::Widths::of16, i32 4 specs::Numbers::Int::Widths::of32,
    i64 8 specs::Numbers::Int::Widths::of64, i128 16 specs::Numbers::Int::Widths::of128, isize 8 specs::Numbers::Int::Widths::of_word
}

macro_rules! from_bytes {
    ($($T:ident $Signed:ident $bits:literal $bytes:literal),*) => {$(
        impl $T {
            #[inline]
            pub const fn from_ne_bytes(bytes: [u8; $bytes]) -> $T
                ensures {
                    (result ≡ specs.bits.of_little_endian bytes)
                    × (specs.bits.little_endian $bytes result ≡ bytes)
                }
            {
                $T::from_le_bytes(bytes)
            }
        }

        impl $Signed {
            #[inline]
            pub const fn from_ne_bytes(bytes: [u8; $bytes]) -> $Signed
                ensures { result ≡ specs.int.signed $bits (specs.bits.of_little_endian bytes) }
            {
                $Signed::from_le_bytes(bytes)
            }
        }
    )*};
}

from_bytes!(u8 i8 8 1, u16 i16 16 2, u32 i32 32 4, u64 i64 64 8, u128 i128 128 16);

impl usize {
    #[inline]
    pub const fn from_ne_bytes(bytes: [u8; 8]) -> usize
        ensures { result ≡ specs.bits.of_little_endian bytes % 2 ^ usize_bits }
    {
        usize::from_le_bytes(bytes)
    }
}

impl isize {
    #[inline]
    pub const fn from_ne_bytes(bytes: [u8; 8]) -> isize
        ensures { result ≡ specs.int.signed usize_bits (specs.bits.of_little_endian bytes % 2 ^ usize_bits) }
    {
        isize::from_le_bytes(bytes)
    }
}
