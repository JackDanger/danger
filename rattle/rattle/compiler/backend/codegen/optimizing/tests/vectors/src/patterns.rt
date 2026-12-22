// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The indices of shuffles.

use crate::pools::mixed;

const KINDS: u32 = 20;

/// Each differs from the others. The operands have so many lanes, and the result has `made`.
pub fn patterns(first: u32, second: u32, made: u32) -> Vec<Vec<u32>> {
    let mut found: Vec<Vec<u32>> = Vec::new();
    for kind in 0..KINDS {
        let mut indices = Vec::new();
        for lane in 0..made {
            indices.push(index(kind, first, made, lane) % (first + second));
        }
        if !found.contains(&indices) {
            found.push(indices);
        }
    }
    found
}

fn index(kind: u32, first: u32, made: u32, lane: u32) -> u32 {
    let side = lane % 2 * first;
    match kind {
        0 => lane,
        1 => made - 1 - lane,
        2 => 0,
        3 => first - 1,
        4 => first + first / 2,
        5 => side + lane / 2,
        6 => side + lane / 2 + first / 2,
        7 => 2 * lane,
        8 => 2 * lane + 1,
        9 => lane + 1,
        10 => lane + 3,
        11 => lane + first / 2,
        12 => (lane + 1) % first,
        13 => side + lane,
        14 => lane ^ 1,
        15 => lane ^ 3,
        16 => lane / 4 * 2 + lane % 4 / 2 + side + lane / 8 * 4,
        17 => low_half(mixed(lane as u64)) % first,
        18 => lane / 16 * 16 + low_half(mixed(lane as u64 + 64)) % 16,
        _ => low_half(mixed(lane as u64 + 128) >> 8),
    }
}

fn low_half(word: u64) -> u32 {
    (word & 0xFFFF_FFFF) as u32
}
