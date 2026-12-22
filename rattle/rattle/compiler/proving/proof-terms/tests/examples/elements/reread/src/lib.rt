// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An element that is reached again has one goal and one entry, until its list or its index changes.

/// Each end of a range reads the element.
fn word_byte_at(text: &[u8], at: usize) -> u8
    requires { at < length text.now }
    ensures { result < 128 }
{
    if matches!(text[at], b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z' | b'_') {
        text[at]
    } else {
        0
    }
}

/// So does the binding.
fn digit_at(text: &[u8], at: usize) -> u8
    requires { at < length text.now }
    ensures { result < 16 }
{
    match text[at] {
        digit @ b'0'..=b'9' => digit - b'0',
        letter @ b'a'..=b'f' => letter - b'a' + 10,
        _ => 0,
    }
}

fn count_down(counts: &mut [u8; 4], at: usize)
    requires { at < 4 }
{
    if counts[at] > 0 {
        counts[at] -= 1;
    }
}

/// Only one way has read it before the join.
fn read_on_one_way(text: &[u8], is_wanted: bool) -> u8
    requires { 0 < length text.now }
{
    let first = if is_wanted { text[0] } else { 0 };
    text[0] - first
}
