// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Division of vectors of integers, a lane at a time, since MIR has no such operation on vectors.

use crate::ops::{Div, Rem};
use crate::simd::{LaneCount, Lanes, Simd, SupportedLaneCount};

struct Quotient;

struct Remainder;

trait Divides<Part>: Copy {
    ghost zero: { Self };
    ghost gives: { Self → Self → Self };

    fn is_zero(self) -> bool
        ensures { (result ≡ true) ↔ (self ≡ zero) };

    fn divide(self, divisor: Self) -> Self
        requires { divisor ≢ zero }
        ensures { result ≡ gives self divisor };
}

#[inline]
fn by_lanes<Part, T: Lanes<N> + Divides<Part>, const N: usize>(
    dividends: Simd<T, N>,
    divisors: Simd<T, N>,
    message: &'static str,
) -> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures value { result ≡ specs.simd.zip_with T-Divides.gives dividends divisors }
    ensures nonzero { specs.simd_lanes.NoneIs T-Divides.zero divisors }
    panics_only_if { ¬ specs.simd_lanes.NoneIs T-Divides.zero divisors ⊎ bounds-panic }
{
    let (from, by) = (dividends.to_array(), divisors.to_array());
    let (mut to, mut i) = (from, 0);
    while i < N {
        if by[i].is_zero() {
            crate::panicking::abort(message);
        }
        to[i] = from[i].divide(by[i]);
        i += 1;
    }
    Simd::from_array(to)
}

macro_rules! operator {
    (
        $T:ident $bits:literal $zero:path, $gives:path,
        $Trait:ident $method:ident $Part:ident $in_lane:ident $message:literal
    ) => {
        impl Divides<$Part> for $T {
            ghost zero = { $zero };
            ghost gives = { $gives $bits };

            #[inline]
            fn is_zero(self) -> bool {
                self == 0
            }

            #[inline]
            fn divide(self, divisor: $T) -> $T {
                self.$in_lane(divisor)
            }
        }

        impl<const N: usize> $Trait for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = {
                λ a b result.
                    specs.simd_lanes.NoneIs $zero b
                    × (result ≡ specs.simd.zip_with ( $gives $bits ) a b)
            };

            #[inline]
            fn $method(self, other: Self) -> Self
                panics_only_if { ¬ specs.simd_lanes.NoneIs $zero other }
            {
                by_lanes::<$Part, $T, N>(self, other, $message)
            }
        }
    };
}

macro_rules! division {
    ($zero:path, $quotient:path, $remainder:path: $($T:ident $bits:literal)*) => {$(
        operator!($T $bits $zero, $quotient, Div div Quotient wrapping_div "attempt to divide by zero");
        operator!(
            $T $bits $zero, $remainder,
            Rem rem Remainder wrapping_rem "attempt to calculate the remainder with a divisor of zero"
        );
    )*};
}

division! {
    specs::Numbers::Lanes::Division::unsigned_zero,
    specs::Numbers::Lanes::Division::unsigned_quotient,
    specs::Numbers::Lanes::Division::unsigned_remainder:
    u8 8 u16 16 u32 32 u64 64
}
division! {
    specs::Numbers::Int::signed_zero,
    specs::Numbers::Lanes::Division::signed_quotient,
    specs::Numbers::Lanes::Division::signed_remainder:
    i8 8 i16 16 i32 32 i64 64
}
