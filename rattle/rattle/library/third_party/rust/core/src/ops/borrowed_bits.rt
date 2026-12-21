// Modified by Anthropic, 2026-12-14

//! `&`, `|`, `^` and `!` on a value behind a `&`. An operator does this by itself, so these are for generic code.

use crate::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Not};

macro_rules! bitwise {
    ($Trait:ident $method:ident, $Assign:ident $assign:ident, $Gives:path: $($T:ident)*) => {$(
        impl<'a> $Trait<&'a $T> for $T {
            type Output = $T;

            ghost gives = { λ a b. $Gives a b.now };

            #[inline]
            fn $method(self, other: &'a $T) -> $T {
                $Trait::$method(self, *other)
            }
        }

        impl<'a> $Trait<$T> for &'a $T {
            type Output = $T;

            ghost gives = { λ a b. $Gives a.now b };

            #[inline]
            fn $method(self, other: $T) -> $T {
                $Trait::$method(*self, other)
            }
        }

        impl<'a, 'b> $Trait<&'b $T> for &'a $T {
            type Output = $T;

            ghost gives = { λ a b. $Gives a.now b.now };

            #[inline]
            fn $method(self, other: &'b $T) -> $T {
                $Trait::$method(*self, *other)
            }
        }

        impl<'a> $Assign<&'a $T> for $T {
            ghost gives = { λ a b. $Gives a b.now };

            #[inline]
            fn $assign(&mut self, other: &'a $T) {
                *self = $Trait::$method(*self, *other);
            }
        }
    )*};
    ($Trait:ident $method:ident, $Assign:ident $assign:ident, $Gives:path; $($T:ident $at:path),*) => {$(
        impl<'a> $Trait<&'a $T> for $T {
            type Output = $T;

            ghost gives = { λ a b result. $at usize_bits λ bits. $Gives bits a b.now result };

            #[inline]
            fn $method(self, other: &'a $T) -> $T {
                $Trait::$method(self, *other)
            }
        }

        impl<'a> $Trait<$T> for &'a $T {
            type Output = $T;

            ghost gives = { λ a b result. $at usize_bits λ bits. $Gives bits a.now b result };

            #[inline]
            fn $method(self, other: $T) -> $T {
                $Trait::$method(*self, other)
            }
        }

        impl<'a, 'b> $Trait<&'b $T> for &'a $T {
            type Output = $T;

            ghost gives = { λ a b result. $at usize_bits λ bits. $Gives bits a.now b.now result };

            #[inline]
            fn $method(self, other: &'b $T) -> $T {
                $Trait::$method(*self, *other)
            }
        }

        impl<'a> $Assign<&'a $T> for $T {
            ghost gives = { λ a b result. $at usize_bits λ bits. $Gives bits a b.now result };

            #[inline]
            fn $assign(&mut self, other: &'a $T) {
                *self = $Trait::$method(*self, *other);
            }
        }
    )*};
}

bitwise!(BitAnd bitand, BitAndAssign bitand_assign, specs::Numbers::Int::Operators::IsBoth: bool);
bitwise!(BitAnd bitand, BitAndAssign bitand_assign, specs::Numbers::Int::Operators::IsAnd: u8 u16 u32 u64 u128 usize);
bitwise! {
    BitAnd bitand, BitAndAssign bitand_assign, specs::Numbers::Int::Operators::IsSignedAnd;
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32,
    i64 specs::Numbers::Int::At64, i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}

bitwise!(BitOr bitor, BitOrAssign bitor_assign, specs::Numbers::Int::Operators::IsEither: bool);
bitwise!(BitOr bitor, BitOrAssign bitor_assign, specs::Numbers::Int::Operators::IsOr: u8 u16 u32 u64 u128 usize);
bitwise! {
    BitOr bitor, BitOrAssign bitor_assign, specs::Numbers::Int::Operators::IsSignedOr;
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32,
    i64 specs::Numbers::Int::At64, i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}

bitwise!(BitXor bitxor, BitXorAssign bitxor_assign, specs::Numbers::Int::Operators::IsJustOne: bool);
bitwise!(BitXor bitxor, BitXorAssign bitxor_assign, specs::Numbers::Int::Operators::IsXor: u8 u16 u32 u64 u128 usize);
bitwise! {
    BitXor bitxor, BitXorAssign bitxor_assign, specs::Numbers::Int::Operators::IsSignedXor;
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32,
    i64 specs::Numbers::Int::At64, i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}

impl<'a> Not for &'a bool {
    type Output = bool;

    ghost gives = { λ a result. result ≡ not a.now };

    #[inline]
    fn not(self) -> bool {
        Not::not(*self)
    }
}

macro_rules! negation {
    ($($T:ident $at:path),*) => {$(
        impl<'a> Not for &'a $T {
            type Output = $T;

            ghost gives = { λ a result. $at usize_bits λ bits. result ≡ 2 ^ bits - 1 - a.now };

            #[inline]
            fn not(self) -> $T {
                Not::not(*self)
            }
        }
    )*};
    ($($T:ident)*) => {$(
        impl<'a> Not for &'a $T {
            type Output = $T;

            ghost gives = { λ a result. result ≡ pos 0 -ℤ a.now -ℤ pos 1 };

            #[inline]
            fn not(self) -> $T {
                Not::not(*self)
            }
        }
    )*};
}

negation! {
    u8 specs::Numbers::Int::At8, u16 specs::Numbers::Int::At16, u32 specs::Numbers::Int::At32,
    u64 specs::Numbers::Int::At64, u128 specs::Numbers::Int::At128, usize specs::Numbers::Int::AtWord
}
negation!(i8 i16 i32 i64 i128 isize);
