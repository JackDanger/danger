// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparing many of a table's bytes at once. A mask has a bit for each.
//!
//! It uses the intrinsics, since at O0 the calls of `Simd`'s generic methods cost more than their work.

use super::{EMPTY, WINDOW};
use crate::intrinsics::{
    simd_eq, simd_from_array, simd_select, simd_splat, simd_to_array, simd_to_bitmask,
    trailing_zeros,
};
use core::simd::{i8x16, i8x32, u8x16};
use core::slice::{chunk_at_mut, copy_chunk_at};

/// Every tag, and then the first ones again. A hash's top byte says where the tags for its 16 lanes start.
///
/// They are written out since the bootstrap can't run a loop in a static.
static TAGS: [u8; 255 + WINDOW] = [
    2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
    52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75,
    76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
    100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
    119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137,
    138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156,
    157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175,
    176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194,
    195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213,
    214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232,
    233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251,
    252, 253, 254, 255, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
];

/// A tag is made of the hash's top byte and the key's lane. So even if the hasher leaves that byte 0, keys of
/// different homes don't match.
#[inline(always)]
pub(super) fn tag(hash: u64, lane: usize) -> u8
    requires { lane < 16 }
    ensures { result ≡ specs.window.tag hash lane }
{
    TAGS[(hash >> 56) as usize + lane]
}

/// The tag for each lane. Loading them takes fewer instructions than spreading one byte would.
#[inline(always)]
pub(crate) fn tags(hash: u64) -> u8x16
    ensures { specs.window.AreTags hash result }
{
    simd_from_array(copy_chunk_at(TAGS.as_slice(), (hash >> 56) as usize))
}

#[inline(always)]
pub(super) fn matching(bytes: &[u8], home: usize, wanted: u8x16) -> u64
    requires { home + 16 ≤ length bytes.now }
    ensures {
        specs.window.AreLanes 16
          (λ lane. eqb (specs.window.byte bytes.now (home + lane)) (specs.window.byte wanted lane)) result
    }
{
    let mask: i8x16 = simd_eq(wanted, simd_from_array(copy_chunk_at(bytes, home)));
    simd_to_bitmask(mask)
}

/// Which of the window's lanes have this byte.
#[inline(always)]
pub(super) fn having(bytes: &[u8], home: usize, byte: u8) -> u64
    requires { home + 16 ≤ length bytes.now }
    ensures { specs.window.AreLanes 16 (λ lane. eqb (specs.window.byte bytes.now (home + lane)) byte) result }
{
    matching(bytes, home, simd_splat(byte))
}

#[inline(always)]
pub(crate) fn first_lane(lanes: u64) -> usize
    requires { 0 < lanes }
    ensures { specs.window.IsFirst lanes result }
{
    trailing_zeros(lanes) as usize
}

#[inline(always)]
pub(crate) fn other_lanes(lanes: u64) -> u64
    requires { 0 < lanes }
    ensures { specs.window.IsRest lanes result }
    ensures smaller { result < lanes }
{
    lanes & lanes - 1
}

/// Gives this byte to the lanes past the last home.
#[inline(always)]
pub(super) fn set_end(bytes: &mut [u8], mask: usize, byte: u8)
    requires { mask + 16 ≤ length bytes.old }
    ensures {
        (at : ℕ) → at < mask + 16
        → specs.window.byte bytes.new at ≡ cond (ltb mask at) byte (specs.window.byte bytes.old at)
    }
{
    *chunk_at_mut(bytes, mask + 1) = [byte; WINDOW - 1];
}

#[inline(always)]
pub(super) fn is_marked(bytes: &[u8], mask: usize, home: usize) -> bool
    requires { specs.window.HasMarkFor bytes.now mask home }
    ensures { result ≡ specs.window.is_marked bytes.now mask home }
{
    bytes[mask + WINDOW + 8 + home / 8] as u32 >> home % 8 & 1 != 0
}

/// It only decides when to grow, so no contract says that it is right.
#[inline(always)]
pub(super) fn mark_count(bytes: &[u8], mask: usize) -> u64
    requires { specs.window.HasMarkFor bytes.now mask 0 }
{
    u64::from_le_bytes(copy_chunk_at(bytes, mask + WINDOW))
}

#[inline(always)]
fn set_mark_count(bytes: &mut [u8], mask: usize, count: u64)
    requires { specs.window.HasMarkFor bytes.old mask 0 }
    ensures { specs.window.OnlyMarks mask bytes.old bytes.new }
{
    *chunk_at_mut(bytes, mask + WINDOW) = count.to_le_bytes();
}

#[inline(always)]
pub(super) fn mark(bytes: &mut [u8], mask: usize, home: usize)
    requires { specs.window.HasMarkFor bytes.old mask home }
    ensures { specs.window.is_marked bytes.new mask home ≡ true }
    ensures keeps { specs.window.OnlyMarks mask bytes.old bytes.new }
{
    let count = mark_count(bytes, mask).wrapping_add(!is_marked(bytes, mask, home) as u64);
    set_mark_count(bytes, mask, count);
    bytes[mask + WINDOW + 8 + home / 8] |= 1 << home % 8;
}

#[inline(always)]
pub(super) fn used_of_16(bytes: &[u8]) -> u64
    requires { 16 ≤ length bytes.now }
    ensures { specs.window.AreLanes 16 (λ lane. ltb 0 (specs.window.byte bytes.now lane)) result }
{
    having(bytes, 0, EMPTY) ^ 0xffff
}

#[inline(always)]
pub(super) fn used_of_32(bytes: &[u8], start: usize) -> u64
    requires { start + 32 ≤ length bytes.now }
    ensures { specs.window.AreLanes 32 (λ lane. ltb 0 (specs.window.byte bytes.now (start + lane))) result }
{
    let empty: i8x32 = simd_eq(
        simd_splat(EMPTY),
        simd_from_array(copy_chunk_at(bytes, start)),
    );
    simd_to_bitmask(empty) ^ 0xffff_ffff
}

/// Writes all of a small table's window. The next search reads it all, and would wait for a narrower write to reach
/// the cache.
#[inline(always)]
pub(super) fn set_lane(bytes: &mut [u8], lane: usize, byte: u8)
    requires { lane < 16 × 16 ≤ length bytes.old }
    ensures { bytes.new ≡ specs.slot.set bytes.old lane byte }
{
    let lanes: u8x16 = simd_from_array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
    let mask: i8x16 = simd_eq(lanes, simd_splat(lane as u8));
    let window = simd_select(
        mask,
        simd_splat(byte),
        simd_from_array(copy_chunk_at(bytes, 0)),
    );
    *chunk_at_mut(bytes, 0) = simd_to_array(window);
}
