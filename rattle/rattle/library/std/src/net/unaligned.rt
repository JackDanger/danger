// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An address's bits, kept as bytes. They need no alignment, so an `IpAddr` has no padding.

#![dialect(Rattle)]

use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
use core::marker::Model;

/// A contract sees the number.
#[derive(Clone, Copy)]
pub(super) struct Bits32 {
    bytes: [u8; 4],
}

impl Model for Bits32 {
    ghost Value = { ℕ };
    ghost Bits32 = { λ bytes. specs.bits.of_little_endian bytes };
}

impl Bits32 {
    #[inline]
    pub(super) const fn new(bits: u32) -> Bits32
        ensures { result ≡ bits }
    {
        Bits32 { bytes: bits.to_le_bytes() }
    }

    #[inline]
    pub(super) const fn get(&self) -> u32
        ensures { result ≡ self.now }
    {
        u32::from_le_bytes(self.bytes)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Bits128 {
    high: [u8; 8],
    low: [u8; 8],
}

impl Model for Bits128 {
    ghost Value = { ℕ };
    ghost Bits128 = { λ high low. specs.bits.of_little_endian high * 2 ^ 64 + specs.bits.of_little_endian low };
}

impl Bits128 {
    #[inline]
    pub(super) const fn new(high: u64, low: u64) -> Bits128
        ensures { result ≡ high * 2 ^ 64 + low }
    {
        Bits128 { high: high.to_le_bytes(), low: low.to_le_bytes() }
    }

    #[inline]
    pub(super) const fn halves(&self) -> (u64, u64)
        ensures { self.now ≡ result.0 * 2 ^ 64 + result.1 }
    {
        (u64::from_le_bytes(self.high), u64::from_le_bytes(self.low))
    }

    #[inline]
    pub(super) const fn get(&self) -> u128
        ensures { result ≡ self.now }
    {
        let (high, low) = self.halves();
        high as u128 * 0x1_0000_0000_0000_0000 + low as u128
    }
}

macro_rules! as_numbers {
    ($($T:ident $bytes:literal),*) => {$(
        impl PartialEq for $T {
            ghost eq = { λ x y. specs.cmp.is_eq (specs.cmp.nat_cmp x y) };

            fn eq(&self, other: &$T) -> bool {
                self.get() == other.get()
            }
        }

        impl Eq for $T {}

        impl PartialOrd for $T {
            ghost partial_cmp = { λ x y. Some (specs.cmp.nat_cmp x y) };

            fn partial_cmp(&self, other: &$T) -> Option<Ordering> {
                Some(Ord::cmp(&self.get(), &other.get()))
            }
        }

        impl Ord for $T {
            ghost cmp = { specs.cmp.nat_cmp };

            fn cmp(&self, other: &$T) -> Ordering {
                Ord::cmp(&self.get(), &other.get())
            }
        }

        impl Hash for $T {
            ghost hash = { specs.hash.unsigned $bytes };

            #[inline]
            fn hash<H: Hasher>(&self, state: &mut H) {
                self.get().hash(state);
            }
        }
    )*};
}

as_numbers!(Bits32 4, Bits128 16);
