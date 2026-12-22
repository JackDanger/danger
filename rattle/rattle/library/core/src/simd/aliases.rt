// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short names for vectors and masks.

use crate::simd::{Mask, Simd};

macro_rules! aliases {
    ($($V:ident $T:ty: $x1:ident $x2:ident $x4:ident $x8:ident $x16:ident $x32:ident $x64:ident;)*) => {$(
        pub type $x1 = $V<$T, 1>;
        pub type $x2 = $V<$T, 2>;
        pub type $x4 = $V<$T, 4>;
        pub type $x8 = $V<$T, 8>;
        pub type $x16 = $V<$T, 16>;
        pub type $x32 = $V<$T, 32>;
        pub type $x64 = $V<$T, 64>;
    )*};
}

aliases! {
    Simd u8: u8x1 u8x2 u8x4 u8x8 u8x16 u8x32 u8x64;
    Simd u16: u16x1 u16x2 u16x4 u16x8 u16x16 u16x32 u16x64;
    Simd u32: u32x1 u32x2 u32x4 u32x8 u32x16 u32x32 u32x64;
    Simd u64: u64x1 u64x2 u64x4 u64x8 u64x16 u64x32 u64x64;
    Simd usize: usizex1 usizex2 usizex4 usizex8 usizex16 usizex32 usizex64;
    Simd i8: i8x1 i8x2 i8x4 i8x8 i8x16 i8x32 i8x64;
    Simd i16: i16x1 i16x2 i16x4 i16x8 i16x16 i16x32 i16x64;
    Simd i32: i32x1 i32x2 i32x4 i32x8 i32x16 i32x32 i32x64;
    Simd i64: i64x1 i64x2 i64x4 i64x8 i64x16 i64x32 i64x64;
    Simd f32: f32x1 f32x2 f32x4 f32x8 f32x16 f32x32 f32x64;
    Simd f64: f64x1 f64x2 f64x4 f64x8 f64x16 f64x32 f64x64;
    Mask i8: mask8x1 mask8x2 mask8x4 mask8x8 mask8x16 mask8x32 mask8x64;
    Mask i16: mask16x1 mask16x2 mask16x4 mask16x8 mask16x16 mask16x32 mask16x64;
    Mask i32: mask32x1 mask32x2 mask32x4 mask32x8 mask32x16 mask32x32 mask32x64;
    Mask i64: mask64x1 mask64x2 mask64x4 mask64x8 mask64x16 mask64x32 mask64x64;
}
