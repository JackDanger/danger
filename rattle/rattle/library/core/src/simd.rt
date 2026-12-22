// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors of numbers, whose operations work on every lane at once.

mod aliases;
mod assign;
mod blocks;
mod bytes;
pub(crate) mod casts;
pub mod cmp;
mod division;
mod elementary;
mod exact;
mod floats;
mod integers;
mod lanes;
pub(crate) mod mask;
mod memory;
mod moves;
pub mod num;
pub mod prelude;
pub(crate) mod shuffles;
mod vector;
mod views;

pub use aliases::*;
pub use bytes::ToBytes;
pub use casts::CastLanes;
pub use crate::simd_swizzle;
pub use elementary::Elementary;
pub use mask::{Mask, MaskElement, MaskLanes, Select};
pub use num::StdFloat;
pub use vector::Lanes;

use crate::marker::Owns;

/// `N` lanes of type `T`. It lies in memory as `[T; N]` does, but is aligned to its size.
#[lang = "simd"]
pub struct Simd<T: SimdElement, const N: usize>
where
    LaneCount<N>: SupportedLaneCount;

impl<T: SimdElement, const N: usize> Copy for Simd<T, N> where LaneCount<N>: SupportedLaneCount {}

unsafe impl<T: SimdElement, const N: usize> Owns for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount
{
    ghost Value = { List T };
    ghost decode = { specs.decode_list T-decode };
    ghost definition = { specs.simd_definition Self-mir T-name };
}

unsafe impl<T: SimdElement, const N: usize> Sync for Simd<T, N> where LaneCount<N>: SupportedLaneCount {}

/// A type that a lane can have. Only core implements it.
#[lang = "simd_element"]
pub trait SimdElement: Copy {}

impl SimdElement for u8 {}
impl SimdElement for u16 {}
impl SimdElement for u32 {}
impl SimdElement for u64 {}
impl SimdElement for usize {}
impl SimdElement for i8 {}
impl SimdElement for i16 {}
impl SimdElement for i32 {}
impl SimdElement for i64 {}
impl SimdElement for f32 {}
impl SimdElement for f64 {}

/// A number of lanes, as a type that a bound can name.
pub struct LaneCount<const N: usize>;

/// A number of lanes that a vector can have. Only core implements it.
#[lang = "supported_lane_count"]
pub trait SupportedLaneCount {}

impl SupportedLaneCount for LaneCount<1> {}
impl SupportedLaneCount for LaneCount<2> {}
impl SupportedLaneCount for LaneCount<4> {}
impl SupportedLaneCount for LaneCount<8> {}
impl SupportedLaneCount for LaneCount<16> {}
impl SupportedLaneCount for LaneCount<32> {}
impl SupportedLaneCount for LaneCount<64> {}
