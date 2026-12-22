// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An integer's bytes with the most significant first, and those of a signed one.

use crate::intrinsics::truncating_cast;

macro_rules! bytes {
    ($($T:ident $Signed:ident $bits:literal $bytes:literal),*) => {$(
        impl $T {
            #[inline]
            pub const fn to_be_bytes(self) -> [u8; $bytes]
                ensures { result ≡ specs.bits.big_endian $bytes self }
            {
                self.swap_bytes().to_le_bytes()
            }

            #[inline]
            pub const fn from_be_bytes(bytes: [u8; $bytes]) -> $T
                ensures {
                    (result ≡ specs.bits.of_big_endian bytes)
                    × (specs.bits.big_endian $bytes result ≡ bytes)
                }
            {
                $T::from_le_bytes(bytes).swap_bytes()
            }
        }

        impl $Signed {
            pub const BITS: u32 = $T::BITS;

            #[inline]
            pub const fn to_le_bytes(self) -> [u8; $bytes]
                ensures { result ≡ specs.bits.little_endian $bytes (specs.int.unsigned $bits self) }
            {
                self.cast_unsigned().to_le_bytes()
            }

            #[inline]
            pub const fn to_be_bytes(self) -> [u8; $bytes]
                ensures { result ≡ specs.bits.big_endian $bytes (specs.int.unsigned $bits self) }
            {
                self.cast_unsigned().to_be_bytes()
            }

            #[inline]
            pub const fn from_le_bytes(bytes: [u8; $bytes]) -> $Signed
                ensures { result ≡ specs.int.signed $bits (specs.bits.of_little_endian bytes) }
            {
                $T::from_le_bytes(bytes).cast_signed()
            }

            #[inline]
            pub const fn from_be_bytes(bytes: [u8; $bytes]) -> $Signed
                ensures { result ≡ specs.int.signed $bits (specs.bits.of_big_endian bytes) }
            {
                $T::from_be_bytes(bytes).cast_signed()
            }
        }
    )*};
}

bytes!(u8 i8 8 1, u16 i16 16 2, u32 i32 32 4, u64 i64 64 8, u128 i128 128 16);

impl usize {
    #[inline]
    pub const fn from_be_bytes(bytes: [u8; 8]) -> usize
        ensures { result ≡ specs.bits.of_big_endian bytes % 2 ^ usize_bits }
    {
        truncating_cast(u64::from_be_bytes(bytes))
    }

    #[inline]
    pub const fn to_be_bytes(self) -> [u8; 8]
        ensures { result ≡ specs.bits.big_endian 8 self }
    {
        (self as u64).to_be_bytes()
    }
}

impl isize {
    pub const BITS: u32 = usize::BITS;

    #[inline]
    pub const fn to_le_bytes(self) -> [u8; 8]
        ensures { result ≡ specs.bits.little_endian 8 (specs.int.unsigned usize_bits self) }
    {
        truncating_cast::<isize, usize>(self).to_le_bytes()
    }

    #[inline]
    pub const fn to_be_bytes(self) -> [u8; 8]
        ensures { result ≡ specs.bits.big_endian 8 (specs.int.unsigned usize_bits self) }
    {
        truncating_cast::<isize, usize>(self).to_be_bytes()
    }

    #[inline]
    pub const fn from_le_bytes(bytes: [u8; 8]) -> isize
        ensures { result ≡ specs.int.signed usize_bits (specs.bits.of_little_endian bytes % 2 ^ usize_bits) }
    {
        truncating_cast(usize::from_le_bytes(bytes))
    }

    #[inline]
    pub const fn from_be_bytes(bytes: [u8; 8]) -> isize
        ensures { result ≡ specs.int.signed usize_bits (specs.bits.of_big_endian bytes % 2 ^ usize_bits) }
    {
        truncating_cast(usize::from_be_bytes(bytes))
    }
}
