// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The impls for numbers that only call another: `a += b`, and a shift by an amount that isn't a `u64`.
//!
//! Each names its types, since a generic one would overlap a program's own.

use crate::intrinsics::truncating_cast;
use crate::ops::{
    Add, AddAssign, BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Div, DivAssign,
    Mul, MulAssign, Rem, RemAssign, Shl, ShlAssign, Shr, ShrAssign, Sub, SubAssign,
};

// ---- Two operands of one type

macro_rules! checked {
    (
        $Trait:ident $method:ident, $Assign:ident $assign:ident:
        $($Panics:path, $Gives:path: $($T:ident $width:path),*);*
    ) => {$($(
        impl $Assign for $T {
            ghost gives = { $Gives };

            #[inline]
            fn $assign(&mut self, other: $T)
                panics_only_if { $Panics ( $width usize_bits) self.old other }
            {
                *self = $Trait::$method(*self, other);
            }
        }
    )*)*};
}

checked! {
    Add add, AddAssign add_assign:
    specs::Numbers::Int::Operators::SumPanics, specs::Numbers::Int::Operators::IsSum:
        u8 specs::Numbers::Int::Widths::of8, u16 specs::Numbers::Int::Widths::of16, u32 specs::Numbers::Int::Widths::of32,
        u64 specs::Numbers::Int::Widths::of64, u128 specs::Numbers::Int::Widths::of128, usize specs::Numbers::Int::Widths::of_word;
    specs::Numbers::Int::Operators::SignedSumPanics, specs::Numbers::Int::Operators::IsSignedSum:
        i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
        i64 specs::Numbers::Int::Widths::of64, i128 specs::Numbers::Int::Widths::of128, isize specs::Numbers::Int::Widths::of_word
}

checked! {
    Sub sub, SubAssign sub_assign:
    specs::Numbers::Int::Operators::DifferencePanics, specs::Numbers::Int::Operators::IsDifference:
        u8 specs::Numbers::Int::Widths::of8, u16 specs::Numbers::Int::Widths::of16, u32 specs::Numbers::Int::Widths::of32,
        u64 specs::Numbers::Int::Widths::of64, u128 specs::Numbers::Int::Widths::of128, usize specs::Numbers::Int::Widths::of_word;
    specs::Numbers::Int::Operators::SignedDifferencePanics, specs::Numbers::Int::Operators::IsSignedDifference:
        i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
        i64 specs::Numbers::Int::Widths::of64, i128 specs::Numbers::Int::Widths::of128, isize specs::Numbers::Int::Widths::of_word
}

checked! {
    Mul mul, MulAssign mul_assign:
    specs::Numbers::Int::Operators::ProductPanics, specs::Numbers::Int::Operators::IsProduct:
        u8 specs::Numbers::Int::Widths::of8, u16 specs::Numbers::Int::Widths::of16, u32 specs::Numbers::Int::Widths::of32,
        u64 specs::Numbers::Int::Widths::of64, u128 specs::Numbers::Int::Widths::of128, usize specs::Numbers::Int::Widths::of_word;
    specs::Numbers::Int::Operators::SignedProductPanics, specs::Numbers::Int::Operators::IsSignedProduct:
        i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
        i64 specs::Numbers::Int::Widths::of64, i128 specs::Numbers::Int::Widths::of128, isize specs::Numbers::Int::Widths::of_word
}

checked! {
    Div div, DivAssign div_assign:
    specs::Numbers::Int::Operators::QuotientPanics, specs::Numbers::Int::Operators::IsQuotient:
        u8 specs::Numbers::Int::Widths::of8, u16 specs::Numbers::Int::Widths::of16, u32 specs::Numbers::Int::Widths::of32,
        u64 specs::Numbers::Int::Widths::of64, u128 specs::Numbers::Int::Widths::of128, usize specs::Numbers::Int::Widths::of_word;
    specs::Numbers::Int::Operators::SignedQuotientPanics, specs::Numbers::Int::Operators::IsSignedQuotient:
        i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
        i64 specs::Numbers::Int::Widths::of64, i128 specs::Numbers::Int::Widths::of128, isize specs::Numbers::Int::Widths::of_word
}

checked! {
    Rem rem, RemAssign rem_assign:
    specs::Numbers::Int::Operators::QuotientPanics, specs::Numbers::Int::Operators::IsRemainder:
        u8 specs::Numbers::Int::Widths::of8, u16 specs::Numbers::Int::Widths::of16, u32 specs::Numbers::Int::Widths::of32,
        u64 specs::Numbers::Int::Widths::of64, u128 specs::Numbers::Int::Widths::of128, usize specs::Numbers::Int::Widths::of_word;
    specs::Numbers::Int::Operators::SignedQuotientPanics, specs::Numbers::Int::Operators::IsSignedRemainder:
        i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
        i64 specs::Numbers::Int::Widths::of64, i128 specs::Numbers::Int::Widths::of128, isize specs::Numbers::Int::Widths::of_word
}

macro_rules! unchecked {
    ($Trait:ident $method:ident, $Assign:ident $assign:ident, $Gives:path: $($T:ident)*) => {$(
        impl $Assign for $T {
            ghost gives = { $Gives };

            #[inline]
            fn $assign(&mut self, other: $T) {
                *self = $Trait::$method(*self, other);
            }
        }
    )*};
    ($Trait:ident $method:ident, $Assign:ident $assign:ident, $Gives:path; $($T:ident $at:path),*) => {$(
        impl $Assign for $T {
            ghost gives = { λ a b result. $at usize_bits λ bits. $Gives bits a b result };

            #[inline]
            fn $assign(&mut self, other: $T) {
                *self = $Trait::$method(*self, other);
            }
        }
    )*};
}

unchecked!(BitAnd bitand, BitAndAssign bitand_assign, specs::Numbers::Int::Operators::IsBoth: bool);
unchecked!(BitAnd bitand, BitAndAssign bitand_assign, specs::Numbers::Int::Operators::IsAnd: u8 u16 u32 u64 u128 usize);
unchecked! {
    BitAnd bitand, BitAndAssign bitand_assign, specs::Numbers::Int::Operators::IsSignedAnd;
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32, i64 specs::Numbers::Int::At64,
    i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}
unchecked!(BitOr bitor, BitOrAssign bitor_assign, specs::Numbers::Int::Operators::IsEither: bool);
unchecked!(BitOr bitor, BitOrAssign bitor_assign, specs::Numbers::Int::Operators::IsOr: u8 u16 u32 u64 u128 usize);
unchecked! {
    BitOr bitor, BitOrAssign bitor_assign, specs::Numbers::Int::Operators::IsSignedOr;
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32, i64 specs::Numbers::Int::At64,
    i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}
unchecked!(BitXor bitxor, BitXorAssign bitxor_assign, specs::Numbers::Int::Operators::IsJustOne: bool);
unchecked!(BitXor bitxor, BitXorAssign bitxor_assign, specs::Numbers::Int::Operators::IsXor: u8 u16 u32 u64 u128 usize);
unchecked! {
    BitXor bitxor, BitXorAssign bitxor_assign, specs::Numbers::Int::Operators::IsSignedXor;
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32, i64 specs::Numbers::Int::At64,
    i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}

macro_rules! floats {
    ($Trait:ident $method:ident, $Assign:ident $assign:ident, $Gives:path) => {
        floats!($Trait $method, $Assign $assign, $Gives, f32 specs::Numbers::F64::Methods::binary32);
        floats!($Trait $method, $Assign $assign, $Gives, f64 specs::Numbers::F64::Methods::binary64);
    };
    (
        $Trait:ident $method:ident, $Assign:ident $assign:ident,
        $Gives:path, $T:ident $format:path
    ) => {
        impl $Assign for $T {
            ghost gives = { $Gives $format };

            #[inline]
            fn $assign(&mut self, other: $T) {
                *self = $Trait::$method(*self, other);
            }
        }
    };
}

floats!(Add add, AddAssign add_assign, specs::Numbers::F64::Operators::IsSum);
floats!(Sub sub, SubAssign sub_assign, specs::Numbers::F64::Operators::IsDifference);
floats!(Mul mul, MulAssign mul_assign, specs::Numbers::F64::Operators::IsProduct);
floats!(Div div, DivAssign div_assign, specs::Numbers::F64::Operators::IsQuotient);
floats!(Rem rem, RemAssign rem_assign, specs::Numbers::F64::Operators::IsRemainder);

// ---- Shifts. Every pair of types would take over 1,700 impls, so only the usual amounts have them.

/// As a `u64`, a negative amount is too large, so it still panics.
macro_rules! shift {
    (
        $Trait:ident $method:ident, $Assign:ident $assign:ident:
        $($Gives:path: $($T:ident $width:path => $($Unsigned:ident)*, $($Signed:ident)*);*)|*
    ) => {$($(
        $(shift!($Trait $method, $Assign $assign, $Gives, $T $width, $Unsigned, specs::Numbers::Int::Operators::unsigned_amount);)*
        $(shift!($Trait $method, $Assign $assign, $Gives, $T $width, $Signed, specs::Numbers::Int::Operators::signed_amount);)*
    )*)*};
    (
        $Trait:ident $method:ident, $Assign:ident $assign:ident,
        $Gives:path, $T:ident $width:path, $Amount:ident, $amount_of:path
    ) => {
        impl $Trait<$Amount> for $T {
            type Output = $T;

            ghost gives = { λ a amount. $Gives ( $width usize_bits) a ($amount_of amount) };

            #[inline]
            fn $method(self, other: $Amount) -> $T
                panics_only_if { ( $width usize_bits) ≤ $amount_of other }
            {
                $Trait::$method(self, truncating_cast::<$Amount, u64>(other))
            }
        }

        impl $Assign<$Amount> for $T {
            ghost gives = { λ a amount. $Gives ( $width usize_bits) a ($amount_of amount) };

            #[inline]
            fn $assign(&mut self, other: $Amount)
                panics_only_if { ( $width usize_bits) ≤ $amount_of other }
            {
                *self = $Trait::$method(*self, other);
            }
        }
    };
}

shift! {
    Shl shl, ShlAssign shl_assign:
    specs::Numbers::Int::Operators::ShiftsLeft:
        u8 specs::Numbers::Int::Widths::of8 => u8 u32 usize, i32;
        u16 specs::Numbers::Int::Widths::of16 => u8 u16 u32 usize, i32;
        u32 specs::Numbers::Int::Widths::of32 => u8 u32 usize, i32;
        u64 specs::Numbers::Int::Widths::of64 => u8 u32 usize, i32;
        u128 specs::Numbers::Int::Widths::of128 => u8 u32 usize, i32;
        usize specs::Numbers::Int::Widths::of_word => u8 u32 usize, i32
    | specs::Numbers::Int::Operators::ShiftsSignedLeft:
        i8 specs::Numbers::Int::Widths::of8 => u8 u32 usize, i32 i8;
        i16 specs::Numbers::Int::Widths::of16 => u8 u32 usize, i32 i16;
        i32 specs::Numbers::Int::Widths::of32 => u8 u32 usize, i32;
        i64 specs::Numbers::Int::Widths::of64 => u8 u32 usize, i32 i64;
        i128 specs::Numbers::Int::Widths::of128 => u8 u32 usize, i32;
        isize specs::Numbers::Int::Widths::of_word => u8 u32 usize, i32 isize
}

shift! {
    Shr shr, ShrAssign shr_assign:
    specs::Numbers::Int::Operators::ShiftsRight:
        u8 specs::Numbers::Int::Widths::of8 => u8 u32 usize, i32;
        u16 specs::Numbers::Int::Widths::of16 => u8 u16 u32 usize, i32;
        u32 specs::Numbers::Int::Widths::of32 => u8 u32 usize, i32;
        u64 specs::Numbers::Int::Widths::of64 => u8 u32 usize, i32;
        u128 specs::Numbers::Int::Widths::of128 => u8 u32 usize, i32;
        usize specs::Numbers::Int::Widths::of_word => u8 u32 usize, i32
    | specs::Numbers::Int::Operators::ShiftsSignedRight:
        i8 specs::Numbers::Int::Widths::of8 => u8 u32 usize, i32 i8;
        i16 specs::Numbers::Int::Widths::of16 => u8 u32 usize, i32 i16;
        i32 specs::Numbers::Int::Widths::of32 => u8 u32 usize, i32;
        i64 specs::Numbers::Int::Widths::of64 => u8 u32 usize, i32 i64;
        i128 specs::Numbers::Int::Widths::of128 => u8 u32 usize, i32;
        isize specs::Numbers::Int::Widths::of_word => u8 u32 usize, i32 isize
}

impl ShlAssign for u64 {
    ghost gives = { specs.operators.ShiftsLeft 64 };

    #[inline]
    fn shl_assign(&mut self, other: u64)
        panics_only_if { 64 ≤ other }
    {
        *self = Shl::shl(*self, other);
    }
}

impl ShrAssign for u64 {
    ghost gives = { specs.operators.ShiftsRight 64 };

    #[inline]
    fn shr_assign(&mut self, other: u64)
        panics_only_if { 64 ≤ other }
    {
        *self = Shr::shr(*self, other);
    }
}
