// Modified by Anthropic, 2026-12-14

//! The operators of `Wrapping` and `Saturating` with an operand behind a reference.

use super::{Saturating, Wrapping};
use crate::ops::{
    Add, AddAssign, BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Div, DivAssign,
    Mul, MulAssign, Neg, Not, Rem, RemAssign, Shl, ShlAssign, Shr, ShrAssign, Sub, SubAssign,
};

/// `$Bounded` is the type whose operator the impl needs.
macro_rules! binary {
    ($Wrapper:ident, $Bounded:ty: $($Trait:ident $method:ident $Assign:ident $assign:ident),*) => {$(
        impl<'a, T: Copy> $Trait<&'a $Wrapper<T>> for $Wrapper<T>
        where
            $Bounded: $Trait<Output = $Bounded>,
        {
            type Output = $Wrapper<T>;

            #[inline]
            fn $method(self, other: &'a $Wrapper<T>) -> $Wrapper<T> {
                $Trait::$method(self, *other)
            }
        }

        impl<'a, T: Copy> $Trait<$Wrapper<T>> for &'a $Wrapper<T>
        where
            $Bounded: $Trait<Output = $Bounded>,
        {
            type Output = $Wrapper<T>;

            #[inline]
            fn $method(self, other: $Wrapper<T>) -> $Wrapper<T> {
                $Trait::$method(*self, other)
            }
        }

        impl<'a, 'b, T: Copy> $Trait<&'b $Wrapper<T>> for &'a $Wrapper<T>
        where
            $Bounded: $Trait<Output = $Bounded>,
        {
            type Output = $Wrapper<T>;

            #[inline]
            fn $method(self, other: &'b $Wrapper<T>) -> $Wrapper<T> {
                $Trait::$method(*self, *other)
            }
        }

        impl<'a, T: Copy> $Assign<&'a $Wrapper<T>> for $Wrapper<T>
        where
            $Bounded: $Trait<Output = $Bounded>,
        {
            #[inline]
            fn $assign(&mut self, other: &'a $Wrapper<T>) {
                *self = $Trait::$method(*self, *other);
            }
        }

        impl<'a, T: Copy> $Assign<&'a T> for $Wrapper<T>
        where
            $Bounded: $Trait<Output = $Bounded>,
        {
            #[inline]
            fn $assign(&mut self, other: &'a T) {
                *self = $Trait::$method(*self, $Wrapper(*other));
            }
        }
    )*};
    ($($Wrapper:ident)*) => {$(
        binary! {
            $Wrapper, $Wrapper<T>:
            Add add AddAssign add_assign, Sub sub SubAssign sub_assign, Mul mul MulAssign mul_assign,
            Div div DivAssign div_assign, Rem rem RemAssign rem_assign
        }
        binary! {
            $Wrapper, T:
            BitAnd bitand BitAndAssign bitand_assign, BitOr bitor BitOrAssign bitor_assign,
            BitXor bitxor BitXorAssign bitxor_assign
        }
    )*};
}

binary!(Wrapping Saturating);

macro_rules! unary {
    ($($Wrapper:ident, $Bounded:ty: $Trait:ident $method:ident;)*) => {$(
        impl<'a, T: Copy> $Trait for &'a $Wrapper<T>
        where
            $Bounded: $Trait<Output = $Bounded>,
        {
            type Output = $Wrapper<T>;

            #[inline]
            fn $method(self) -> $Wrapper<T> {
                $Trait::$method(*self)
            }
        }
    )*};
}

unary! {
    Wrapping, Wrapping<T>: Neg neg;
    Saturating, Saturating<T>: Neg neg;
    Wrapping, T: Not not;
    Saturating, T: Not not;
}

macro_rules! shifts {
    ($($Trait:ident $method:ident $Assign:ident $assign:ident),*) => {$(
        impl<'a, T: Copy> $Trait<&'a usize> for Wrapping<T>
        where
            Wrapping<T>: $Trait<usize, Output = Wrapping<T>>,
        {
            type Output = Wrapping<T>;

            #[inline]
            fn $method(self, amount: &'a usize) -> Wrapping<T> {
                $Trait::$method(self, *amount)
            }
        }

        impl<'a, T: Copy> $Trait<usize> for &'a Wrapping<T>
        where
            Wrapping<T>: $Trait<usize, Output = Wrapping<T>>,
        {
            type Output = Wrapping<T>;

            #[inline]
            fn $method(self, amount: usize) -> Wrapping<T> {
                $Trait::$method(*self, amount)
            }
        }

        impl<'a, 'b, T: Copy> $Trait<&'b usize> for &'a Wrapping<T>
        where
            Wrapping<T>: $Trait<usize, Output = Wrapping<T>>,
        {
            type Output = Wrapping<T>;

            #[inline]
            fn $method(self, amount: &'b usize) -> Wrapping<T> {
                $Trait::$method(*self, *amount)
            }
        }

        impl<'a, T: Copy> $Assign<&'a usize> for Wrapping<T>
        where
            Wrapping<T>: $Trait<usize, Output = Wrapping<T>>,
        {
            #[inline]
            fn $assign(&mut self, amount: &'a usize) {
                *self = $Trait::$method(*self, *amount);
            }
        }
    )*};
}

shifts!(Shl shl ShlAssign shl_assign, Shr shr ShrAssign shr_assign);
