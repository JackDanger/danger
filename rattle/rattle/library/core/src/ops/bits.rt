// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `&`, `|`, `^` and `!`.

#[lang = "bit_and"]
#[default_in_dyn]
pub trait BitAnd<Other = Self> {
    type Output;

    ghost gives: { Self → Other → Self-Output → Type 0 } = { λ _ _ _. ⊤ };

    fn bitand(self, other: Other) -> Self::Output
        ensures { gives self other result };
}

#[lang = "bit_or"]
#[default_in_dyn]
pub trait BitOr<Other = Self> {
    type Output;

    ghost gives: { Self → Other → Self-Output → Type 0 } = { λ _ _ _. ⊤ };

    fn bitor(self, other: Other) -> Self::Output
        ensures { gives self other result };
}

#[lang = "bit_xor"]
#[default_in_dyn]
pub trait BitXor<Other = Self> {
    type Output;

    ghost gives: { Self → Other → Self-Output → Type 0 } = { λ _ _ _. ⊤ };

    fn bitxor(self, other: Other) -> Self::Output
        ensures { gives self other result };
}

#[lang = "not"]
#[default_in_dyn]
pub trait Not {
    type Output;

    ghost gives: { Self → Self-Output → Type 0 } = { λ _ _. ⊤ };

    fn not(self) -> Self::Output
        ensures { gives self result };
}

macro_rules! bitwise {
    ($Trait:ident $method:ident $operator:tt, $Gives:path: $($T:ident)*) => {$(
        impl $Trait for $T {
            type Output = $T;

            ghost gives = { $Gives };

            #[inline]
            fn $method(self, other: $T) -> $T {
                self $operator other
            }
        }
    )*};
    ($Trait:ident $method:ident $operator:tt, $Gives:path; $($T:ident $at:path),*) => {$(
        impl $Trait for $T {
            type Output = $T;

            ghost gives = { λ a b result. $at usize_bits λ bits. $Gives bits a b result };

            #[inline]
            fn $method(self, other: $T) -> $T {
                self $operator other
            }
        }
    )*};
}

bitwise!(BitAnd bitand &, specs::Numbers::Int::Operators::IsBoth: bool);
bitwise!(BitOr bitor |, specs::Numbers::Int::Operators::IsEither: bool);
bitwise!(BitXor bitxor ^, specs::Numbers::Int::Operators::IsJustOne: bool);
bitwise!(BitAnd bitand &, specs::Numbers::Int::Operators::IsAnd: u8 u16 u32 u64 u128 usize);
bitwise!(BitOr bitor |, specs::Numbers::Int::Operators::IsOr: u8 u16 u32 u64 u128 usize);
bitwise!(BitXor bitxor ^, specs::Numbers::Int::Operators::IsXor: u8 u16 u32 u64 u128 usize);
bitwise! {
    BitAnd bitand &, specs::Numbers::Int::Operators::IsSignedAnd;
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32, i64 specs::Numbers::Int::At64,
    i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}

bitwise! {
    BitOr bitor |, specs::Numbers::Int::Operators::IsSignedOr;
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32, i64 specs::Numbers::Int::At64,
    i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}

bitwise! {
    BitXor bitxor ^, specs::Numbers::Int::Operators::IsSignedXor;
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32, i64 specs::Numbers::Int::At64,
    i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}

impl Not for bool {
    type Output = bool;

    ghost gives = { λ a result. result ≡ not a };

    #[inline]
    fn not(self) -> bool {
        !self
    }
}

macro_rules! negation {
    ($($T:ident $at:path),*) => {$(
        impl Not for $T {
            type Output = $T;

            ghost gives = { λ a result. $at usize_bits λ bits. result ≡ 2 ^ bits - 1 - a };

            #[inline]
            fn not(self) -> $T {
                !self
            }
        }
    )*};
    ($($T:ident)*) => {$(
        impl Not for $T {
            type Output = $T;

            ghost gives = { λ a result. result ≡ pos 0 -ℤ a -ℤ pos 1 };

            #[inline]
            fn not(self) -> $T {
                !self
            }
        }
    )*};
}

negation!(u8 specs::Numbers::Int::At8, u16 specs::Numbers::Int::At16, u32 specs::Numbers::Int::At32, u64 specs::Numbers::Int::At64);
negation!(u128 specs::Numbers::Int::At128, usize specs::Numbers::Int::AtWord);
negation!(i8 i16 i32 i64 i128 isize);
