// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants of mathematics, as in `f64::consts::PI`, and the limits again under the modules' names.

macro_rules! constants {
    ($($T:ident)*) => {$(
        pub mod $T {
            pub const RADIX: u32 = <$T>::RADIX;
            pub const MANTISSA_DIGITS: u32 = <$T>::MANTISSA_DIGITS;
            pub const DIGITS: u32 = <$T>::DIGITS;
            pub const MIN_EXP: i32 = <$T>::MIN_EXP;
            pub const MAX_EXP: i32 = <$T>::MAX_EXP;
            pub const MIN_10_EXP: i32 = <$T>::MIN_10_EXP;
            pub const MAX_10_EXP: i32 = <$T>::MAX_10_EXP;
            pub const MIN: $T = <$T>::MIN;
            pub const MAX: $T = <$T>::MAX;
            pub const MIN_POSITIVE: $T = <$T>::MIN_POSITIVE;
            pub const EPSILON: $T = <$T>::EPSILON;
            pub const NAN: $T = <$T>::NAN;
            pub const INFINITY: $T = <$T>::INFINITY;
            pub const NEG_INFINITY: $T = <$T>::NEG_INFINITY;

            pub mod consts {
                pub const PI: $T = 3.141592653589793238463;
                pub const TAU: $T = 6.283185307179586476925;
                pub const GOLDEN_RATIO: $T = 1.618033988749894848205;
                pub const EULER_GAMMA: $T = 0.5772156649015328606065;
                pub const FRAC_PI_2: $T = 1.570796326794896619231;
                pub const FRAC_PI_3: $T = 1.047197551196597746154;
                pub const FRAC_PI_4: $T = 0.7853981633974483096157;
                pub const FRAC_PI_6: $T = 0.5235987755982988730771;
                pub const FRAC_PI_8: $T = 0.3926990816987241548078;
                pub const FRAC_1_PI: $T = 0.3183098861837906715378;
                pub const FRAC_2_PI: $T = 0.6366197723675813430755;
                pub const FRAC_2_SQRT_PI: $T = 1.128379167095512573896;
                pub const SQRT_2: $T = 1.414213562373095048802;
                pub const FRAC_1_SQRT_2: $T = 0.7071067811865475244008;
                pub const E: $T = 2.718281828459045235360;
                pub const LOG2_E: $T = 1.442695040888963407360;
                pub const LOG2_10: $T = 3.321928094887362347870;
                pub const LOG10_E: $T = 0.4342944819032518276511;
                pub const LOG10_2: $T = 0.3010299956639811952137;
                pub const LN_2: $T = 0.6931471805599453094172;
                pub const LN_10: $T = 2.302585092994045684018;
            }
        }
    )*};
}

constants!(f32 f64);
