// Modified by Anthropic, 2026-12-14

//! Arithmetic on a number behind a `&`. An operator does this by itself, so these are for generic code.

use crate::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Rem, RemAssign, Sub, SubAssign};

macro_rules! checked {
    (
        $Trait:ident $method:ident, $Assign:ident $assign:ident:
        $($Panics:path, $Gives:path: $($T:ident $width:path),*);*
    ) => {$($(
        impl<'a> $Trait<&'a $T> for $T {
            type Output = $T;

            ghost gives = { λ a b. $Gives a b.now };

            #[inline]
            fn $method(self, other: &'a $T) -> $T
                panics_only_if { $Panics ( $width usize_bits) self other.now }
            {
                $Trait::$method(self, *other)
            }
        }

        impl<'a> $Trait<$T> for &'a $T {
            type Output = $T;

            ghost gives = { λ a b. $Gives a.now b };

            #[inline]
            fn $method(self, other: $T) -> $T
                panics_only_if { $Panics ( $width usize_bits) self.now other }
            {
                $Trait::$method(*self, other)
            }
        }

        impl<'a, 'b> $Trait<&'b $T> for &'a $T {
            type Output = $T;

            ghost gives = { λ a b. $Gives a.now b.now };

            #[inline]
            fn $method(self, other: &'b $T) -> $T
                panics_only_if { $Panics ( $width usize_bits) self.now other.now }
            {
                $Trait::$method(*self, *other)
            }
        }

        impl<'a> $Assign<&'a $T> for $T {
            ghost gives = { λ a b. $Gives a b.now };

            #[inline]
            fn $assign(&mut self, other: &'a $T)
                panics_only_if { $Panics ( $width usize_bits) self.old other.now }
            {
                *self = $Trait::$method(*self, *other);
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

macro_rules! floats {
    ($Trait:ident $method:ident, $Assign:ident $assign:ident, $Gives:path) => {
        floats!($Trait $method, $Assign $assign, $Gives, f32 specs::Numbers::F64::Methods::binary32);
        floats!($Trait $method, $Assign $assign, $Gives, f64 specs::Numbers::F64::Methods::binary64);
    };
    (
        $Trait:ident $method:ident, $Assign:ident $assign:ident,
        $Gives:path, $T:ident $format:path
    ) => {
        impl<'a> $Trait<&'a $T> for $T {
            type Output = $T;

            ghost gives = { λ a b. $Gives $format a b.now };

            #[inline]
            fn $method(self, other: &'a $T) -> $T {
                $Trait::$method(self, *other)
            }
        }

        impl<'a> $Trait<$T> for &'a $T {
            type Output = $T;

            ghost gives = { λ a b. $Gives $format a.now b };

            #[inline]
            fn $method(self, other: $T) -> $T {
                $Trait::$method(*self, other)
            }
        }

        impl<'a, 'b> $Trait<&'b $T> for &'a $T {
            type Output = $T;

            ghost gives = { λ a b. $Gives $format a.now b.now };

            #[inline]
            fn $method(self, other: &'b $T) -> $T {
                $Trait::$method(*self, *other)
            }
        }

        impl<'a> $Assign<&'a $T> for $T {
            ghost gives = { λ a b. $Gives $format a b.now };

            #[inline]
            fn $assign(&mut self, other: &'a $T) {
                *self = $Trait::$method(*self, *other);
            }
        }
    };
}

floats!(Add add, AddAssign add_assign, specs::Numbers::F64::Operators::IsSum);
floats!(Sub sub, SubAssign sub_assign, specs::Numbers::F64::Operators::IsDifference);
floats!(Mul mul, MulAssign mul_assign, specs::Numbers::F64::Operators::IsProduct);
floats!(Div div, DivAssign div_assign, specs::Numbers::F64::Operators::IsQuotient);
floats!(Rem rem, RemAssign rem_assign, specs::Numbers::F64::Operators::IsRemainder);

macro_rules! negation {
    (signed: $($T:ident $width:path),*) => {$(
        impl<'a> Neg for &'a $T {
            type Output = $T;

            ghost gives = { λ a result. result ≡ pos 0 -ℤ a.now };

            #[inline]
            fn neg(self) -> $T
                panics_only_if { ¬ specs.int.Fits ( $width usize_bits) (pos 0 -ℤ self.now) }
            {
                Neg::neg(*self)
            }
        }
    )*};
    ($($T:ident)*) => {$(
        impl<'a> Neg for &'a $T {
            type Output = $T;

            ghost gives = { λ a. specs.float_operators.IsNegation a.now };

            #[inline]
            fn neg(self) -> $T {
                Neg::neg(*self)
            }
        }
    )*};
}

negation! {
    signed:
        i8 specs::Numbers::Int::Widths::of8, i16 specs::Numbers::Int::Widths::of16, i32 specs::Numbers::Int::Widths::of32,
        i64 specs::Numbers::Int::Widths::of64, i128 specs::Numbers::Int::Widths::of128, isize specs::Numbers::Int::Widths::of_word
}
negation!(f32 f64);
