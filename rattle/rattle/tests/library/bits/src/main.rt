// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counts and rotations at each width, with zero and with amounts of a whole turn or more.

#![total]

const AT_COMPILE_TIME: u32 = 0x00f0u16.rotate_right(6).leading_zeros();

fn counts() -> bool {
    (0xf1u8.count_ones() == 5)
        & (u64::MAX.count_ones() == 64)
        & (0u8.leading_zeros() == 8)
        & (1u16.leading_zeros() == 15)
        & (0u64.leading_zeros() == 64)
        & (0u16.trailing_zeros() == 16)
        & (0u32.trailing_zeros() == 32)
        & (0x100usize.trailing_zeros() == 8)
}

fn rotations() -> bool {
    (0x81u8.rotate_left(9) == 0x03)
        & (0x8001u16.rotate_right(1) == 0xc000)
        & (0x8000_0001u32.rotate_left(32) == 0x8000_0001)
        & (1u64.rotate_left(u32::MAX) == 0x8000_0000_0000_0000)
        & (1usize.rotate_right(u32::MAX) == 2)
}

fn main() -> u8 {
    if counts() & rotations() & (AT_COMPILE_TIME == 0) { 0 } else { 1 }
}
