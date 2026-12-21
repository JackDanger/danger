// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One law serves every width, since the operators say the same at each.

use core::ops::{Div, Rem, Sub};

pub trait Natural: Sub<Output = Self> + Div<Output = Self> + Rem<Output = Self> {
    ghost number: { Self → ℕ };
    ghost adds_back: { (a b result : Self) → Self-Sub.gives a b result → number result + number b ≡ number a };
    ghost shrinks: { (a b result : Self) → Self-Div.gives a b result → 0 < number b × number result ≤ number a };
    ghost is_below: { (a b result : Self) → Self-Rem.gives a b result → number result < number b };
}

pub trait Integer: Div<Output = Self> + Rem<Output = Self> {
    ghost number: { Self → ℤ };
    ghost divides: { (a b result : Self) → Self-Div.gives a b result → ¬ (number b ≡ pos 0) };
    ghost leaves: { (a b result : Self) → Self-Rem.gives a b result → ¬ (number b ≡ pos 0) };
}

macro_rules! naturals {
    ($($T:ident)*) => {$(
        impl Natural for $T {
            ghost number = { λ it. it };
            ghost adds_back = { specs.adds_back };
            ghost shrinks = { specs.shrinks };
            ghost is_below = { specs.is_below };
        }
    )*};
}

naturals!(u8 u16 u32 u64 u128 usize);

macro_rules! integers {
    ($($T:ident)*) => {$(
        impl Integer for $T {
            ghost number = { λ it. it };
            ghost divides = { λ _ _ _ gives. gives.0.0 };
            ghost leaves = { λ _ _ _ gives. gives.0.0 };
        }
    )*};
}

integers!(i8 i16 i32 i64 i128 isize);
