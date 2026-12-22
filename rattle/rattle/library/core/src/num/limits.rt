// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The least and greatest numbers.

impl u8 {
    pub const MIN: u8 = 0;
    pub const MAX: u8 = 0xff;
}

impl u16 {
    pub const MIN: u16 = 0;
    pub const MAX: u16 = 0xffff;
}

impl u32 {
    pub const MIN: u32 = 0;
    pub const MAX: u32 = 0xffff_ffff;
}

impl u64 {
    pub const MIN: u64 = 0;
    pub const MAX: u64 = 0xffff_ffff_ffff_ffff;
}

impl u128 {
    pub const MIN: u128 = 0;
    pub const MAX: u128 = 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff;
}

impl i8 {
    pub const MIN: i8 = -0x80;
    pub const MAX: i8 = 0x7f;
}

impl i16 {
    pub const MIN: i16 = -0x8000;
    pub const MAX: i16 = 0x7fff;
}

impl i32 {
    pub const MIN: i32 = -0x8000_0000;
    pub const MAX: i32 = 0x7fff_ffff;
}

impl i64 {
    pub const MIN: i64 = -0x8000_0000_0000_0000;
    pub const MAX: i64 = 0x7fff_ffff_ffff_ffff;
}

impl i128 {
    pub const MIN: i128 = -0x8000_0000_0000_0000_0000_0000_0000_0000;
    pub const MAX: i128 = 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff;
}

impl usize {
    pub const MIN: usize = 0;
    pub const MAX: usize = !0;
}

impl isize {
    pub const MIN: isize = !isize::MAX;
    pub const MAX: isize = (usize::MAX / 2) as isize;
}

macro_rules! functions {
    ($($T:ident)*) => {$(
        impl $T {
            #[inline]
            pub const fn min_value() -> $T {
                $T::MIN
            }

            #[inline]
            pub const fn max_value() -> $T {
                $T::MAX
            }
        }
    )*};
}

functions!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

/// As in `core::u8::MAX`.
pub(crate) mod modules {
    macro_rules! modules {
        ($($T:ident)*) => {$(
            pub mod $T {
                pub const MIN: $T = $T::MIN;
                pub const MAX: $T = $T::MAX;
            }
        )*};
    }

    modules!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);
}

impl f32 {
    pub const RADIX: u32 = 2;
    pub const MANTISSA_DIGITS: u32 = 24;
    pub const DIGITS: u32 = 6;
    pub const MIN_EXP: i32 = -125;
    pub const MAX_EXP: i32 = 128;
    pub const MIN_10_EXP: i32 = -37;
    pub const MAX_10_EXP: i32 = 38;
    pub const MIN: f32 = -3.4028235e38;
    pub const MAX: f32 = 3.4028235e38;
    pub const MIN_POSITIVE: f32 = 1.1754944e-38;
    pub const EPSILON: f32 = 1.1920929e-7;
    pub const NAN: f32 = f32::from_bits(0x7fc0_0000);
    pub const INFINITY: f32 = 1.0 / 0.0;
    pub const NEG_INFINITY: f32 = -1.0 / 0.0;
}

impl f64 {
    pub const RADIX: u32 = 2;
    pub const MANTISSA_DIGITS: u32 = 53;
    pub const DIGITS: u32 = 15;
    pub const MIN_EXP: i32 = -1021;
    pub const MAX_EXP: i32 = 1024;
    pub const MIN_10_EXP: i32 = -307;
    pub const MAX_10_EXP: i32 = 308;
    pub const MIN: f64 = -1.7976931348623157e308;
    pub const MAX: f64 = 1.7976931348623157e308;
    pub const MIN_POSITIVE: f64 = 2.2250738585072014e-308;
    pub const EPSILON: f64 = 2.220446049250313e-16;
    pub const NAN: f64 = f64::from_bits(0x7ff8_0000_0000_0000);
    pub const INFINITY: f64 = 1.0 / 0.0;
    pub const NEG_INFINITY: f64 = -1.0 / 0.0;
}
