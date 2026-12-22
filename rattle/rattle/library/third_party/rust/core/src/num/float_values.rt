// Modified by Anthropic, 2026-12-14

//! The methods of floats that say what they give.

use crate::cmp::Ordering;
use crate::intrinsics::{abs, bit_cast, choose_bits, rounding_cast, trunc, wrapping_sub};
use crate::num::{FpCategory, MaybeNan};
use crate::num::remainder::{remainder_f32, remainder_f64};

macro_rules! values {
    (
        $T:ident $Bits:ident $format:path, $remainder:ident $rank:ident $sign:literal
        $one:literal $infinity:literal $nan:literal
    ) => {
        impl $T {
            #[inline]
            pub const fn signum(self) -> $T
                ensures { specs.f64.forget_nan_bits result ≡ specs.floats.signum self }
            {
                let bits: $Bits = bit_cast(self);
                let size = bits % (1 << $sign);
                bit_cast::<$Bits, $T>(if size > $infinity { $nan } else { bits - size + $one })
            }

            /// Here -0 is below 0, and a NaN is beyond the infinity of its sign.
            #[inline]
            pub fn total_cmp(&self, other: &$T) -> Ordering
                ensures { result ≡ specs.floats.total_cmp ( $format ) self.now other.now }
            {
                $rank(*self).cmp(&$rank(*other))
            }

            /// The whole quotient that leaves no negative remainder.
            #[inline]
            pub fn div_euclid(self, other: $T) -> $T
                ensures { specs.f64.forget_nan_bits result ≡ specs.floats.div_euclid ( $format ) self other }
            {
                let quotient: MaybeNan<$T> = trunc(rounding_cast::<_, MaybeNan<$T>>(self) / rounding_cast(other));
                choose_bits(if !($remainder(self, other) < 0.0) {
                    quotient
                } else if other > 0.0 {
                    quotient - 1.0
                } else {
                    quotient + 1.0
                })
            }

            #[inline]
            pub fn rem_euclid(self, other: $T) -> $T
                ensures { specs.f64.forget_nan_bits result ≡ specs.floats.rem_euclid ( $format ) self other }
            {
                let rest = $remainder(self, other);
                if rest < 0.0 {
                    choose_bits(rounding_cast::<_, MaybeNan<$T>>(rest) + rounding_cast(abs(other)))
                } else {
                    rest
                }
            }

            #[inline]
            pub const fn classify(self) -> FpCategory
                ensures {
                    elim result [
                      | types.Nan ↦ specs.floats.is_nan self ≡ true
                      | types.Infinite ↦ specs.floats.IsInfinite self
                      | types.Zero ↦ specs.floats.IsZero self
                      | types.Subnormal ↦ specs.floats.IsSubnormal ( $format ) self
                      | types.Normal ↦ specs.floats.IsNormal ( $format ) self
                    ]
                }
            {
                let size = abs(self);
                if size < $T::MIN_POSITIVE {
                    if 0.0 < size { FpCategory::Subnormal } else { FpCategory::Zero }
                } else if size < $T::INFINITY {
                    FpCategory::Normal
                } else if size == size {
                    FpCategory::Infinite
                } else {
                    FpCategory::Nan
                }
            }

            #[inline]
            pub const fn next_up(self) -> $T
                ensures { specs.floats.IsNextUp ( $format ) self result }
            {
                let bits: $Bits = bit_cast(self);
                if !(self < $T::INFINITY) {
                    self
                } else if self == 0.0 {
                    bit_cast::<$Bits, $T>(1)
                } else {
                    bit_cast::<$Bits, $T>(bits - (bits >> $sign) * 2 + 1)
                }
            }

            #[inline]
            pub const fn next_down(self) -> $T
                ensures { specs.floats.IsNextDown ( $format ) self result }
            {
                let bits: $Bits = bit_cast(self);
                if !(self > $T::NEG_INFINITY) {
                    self
                } else if self == 0.0 {
                    bit_cast::<$Bits, $T>((1 << $sign) + 1)
                } else {
                    bit_cast::<$Bits, $T>(bits - 1 + (bits >> $sign) * 2)
                }
            }

            /// It halves first only if the sum overflows.
            #[inline]
            pub const fn midpoint(self, other: $T) -> $T
                ensures { specs.f64.forget_nan_bits result ≡ specs.floats.midpoint ( $format ) self other }
            {
                let (a, b): (MaybeNan<$T>, MaybeNan<$T>) = (rounding_cast(self), rounding_cast(other));
                let sum: $T = choose_bits(a + b);
                choose_bits(if abs(sum) < $T::INFINITY { (a + b) * 0.5 } else { a * 0.5 + b * 0.5 })
            }
        }

        /// It flips every bit of a negative float, and the sign of any other.
        #[inline]
        fn $rank(value: $T) -> $Bits
            ensures { pos result ≡ specs.floats.rank ( $format ) value +ℤ pos (2 ^ $sign) }
        {
            let bits: $Bits = bit_cast(value);
            bits ^ (wrapping_sub(0, bits >> $sign) | 1 << $sign)
        }
    };
}

values!(f32 u32 specs::Numbers::F64::Methods::binary32, remainder_f32 rank_f32 31 0x3f80_0000 0x7f80_0000 0x7fc0_0000);
values!(
    f64 u64 specs::Numbers::F64::Methods::binary64, remainder_f64 rank_f64 63
    0x3ff0_0000_0000_0000 0x7ff0_0000_0000_0000 0x7ff8_0000_0000_0000
);
