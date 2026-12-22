// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every copy within a short array, whose elements don't fill a word.

use core::ptr;

const LEN: usize = 7;

fn copies(from: usize, to: usize, count: usize, overlaps: bool) -> bool {
    let mut values: [u16; LEN] = [0, 1, 2, 3, 4, 5, 6];
    let start = &raw mut values as *mut u16;
    unsafe {
        if overlaps {
            ptr::copy(start.add(from), start.add(to), count);
        } else {
            ptr::copy_nonoverlapping(start.add(from), start.add(to), count);
        }
    }

    let mut index = 0;
    while index < LEN {
        let expected = if to <= index && index < to + count { index - to + from } else { index };
        if values[index] as usize != expected {
            return false;
        }
        index += 1;
    }
    true
}

fn main() -> u8 {
    let mut case = 0;
    while case < LEN * LEN * LEN {
        let (from, to, count) = (case % LEN, case / LEN % LEN, case / LEN / LEN);
        if from + count <= LEN && to + count <= LEN {
            let are_apart = from + count <= to || to + count <= from;
            if !copies(from, to, count, true) || (are_apart && !copies(from, to, count, false)) {
                return 1;
            }
        }
        case += 1;
    }

    // An empty copy may have any pointers.
    unsafe { ptr::copy_nonoverlapping(ptr::null_mut::<u64>(), ptr::null_mut::<u64>(), 0) };
    0
}
