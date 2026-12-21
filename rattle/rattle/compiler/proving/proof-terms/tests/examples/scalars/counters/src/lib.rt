// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `for` over a range knows its counter's bounds, with no invariant about them.

pub fn turns(end: usize) -> usize
    ensures { result ≡ end }
{
    let mut count = 0;
    for i in 0..end {
        count += 1;
    }
    count
}

pub fn is_sorted(bytes: &[u8]) -> bool {
    for i in 1..bytes.len() {
        if bytes[i - 1] > bytes[i] {
            return false;
        }
    }
    true
}

pub fn last_offset(start: u8, end: u8) -> u8 {
    let mut last = 0;
    for i in start..end / 2 {
        if i == 7 {
            continue;
        }
        last = i - start;
    }
    last
}

pub fn last_negated(end: i8) -> i8 {
    let mut last = 0;
    for i in -127..end {
        last = -i;
    }
    last
}
