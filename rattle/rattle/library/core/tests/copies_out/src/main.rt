// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every part of a short slice, copied to every place that has room for it.

use core::slice;

const LEN: usize = 5;

fn copies(from: usize, to: usize, count: usize) -> bool {
    let source: [u16; LEN] = [10, 11, 12, 13, 14];
    let mut target: [u16; LEN] = [0; LEN];
    let whole: &[u16] = &source;
    let part = whole.split_at(from).1.split_at(count).0;
    unsafe { slice::copy_to_raw(part, (&raw mut target as *mut u16).add(to)) };

    let mut index = 0;
    while index < LEN {
        let expected = if to <= index && index < to + count { 10 + index - to + from } else { 0 };
        if target[index] as usize != expected || source[index] as usize != 10 + index {
            return false;
        }
        index += 1;
    }
    true
}

fn main() -> u8 {
    let mut case = 0;
    while case < 6 * 6 * 6 {
        let (from, to, count) = (case % 6, case / 6 % 6, case / 36);
        if from + count <= LEN && to + count <= LEN && !copies(from, to, count) {
            return 1;
        }
        case += 1;
    }
    0
}
