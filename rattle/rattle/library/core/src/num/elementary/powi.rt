// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whole powers, by repeated squaring.

use crate::hint::select_unpredictable;
use crate::intrinsics::{choose_bits, rounding_cast};
use crate::num::MaybeNan;

macro_rules! powi {
    ($T:ident, $power_of:ident, $squared:path, $model:path, $near:path) => {
        /// It makes no square that it won't use, since that could underflow slowly.
        #[inline]
        fn $power_of(base: $T, count: u64) -> MaybeNan<$T>
            requires { 0 < count }
            ensures { result ≡ $squared base count }
        {
            let first: MaybeNan<$T> = rounding_cast(base);
            if count == 1 {
                return first;
            }

            // The loop would multiply these common ones by 1.
            let square = first * first;
            if count == 2 {
                return square;
            }
            if count == 4 {
                return square * square;
            }

            let start = select_unpredictable(count % 2 == 1, first, 1.0);
            let (mut power, mut next, mut rest) = (start, square, count / 2);
            while rest > 1 {
                if rest % 2 == 1 {
                    power *= next;
                }
                next *= next;
                rest /= 2;
            }
            power * next
        }

        impl $T {
            /// It squares repeatedly, so a large exponent loses bits that `powf` keeps.
            #[inline]
            pub fn powi(self, exponent: i32) -> $T
                ensures { specs.f64.forget_nan_bits result ≡ $model self exponent }
                ensures near { $near self exponent result }
            {
                let one: MaybeNan<$T> = 1.0;
                let count = i64::unsigned_abs(exponent as i64);
                choose_bits(if exponent > 0 {
                    $power_of(self, count)
                } else if exponent < 0 {
                    one / $power_of(self, count)
                } else {
                    one
                })
            }
        }
    };
}

powi!(
    f32,
    power_of32,
    specs::Numbers::Elementary::Models::Power::power_of32,
    specs::Numbers::Elementary::Models::Power::powi32,
    specs::Numbers::Elementary::Stepwise::NearPower32
);

powi!(
    f64,
    power_of64,
    specs::Numbers::Elementary::Models::Power::power_of64,
    specs::Numbers::Elementary::Models::Power::powi64,
    specs::Numbers::Elementary::Stepwise::NearPower64
);
