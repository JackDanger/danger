// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds instructions by their bytes, which is enough for code this short.

/// Where `pause` is, if it is there once.
pub fn only_pause(code: &[u8]) -> Option<usize> {
    let mut found = None;
    for index in 1..code.len() {
        if code[index - 1] == 0xF3 && code[index] == 0x90 {
            if found.is_some() {
                return None;
            }
            found = Some(index - 1);
        }
    }
    found
}

/// Whether a jump after this position goes back to it, or to before it.
pub fn is_in_loop(code: &[u8], position: usize) -> bool {
    for index in position..code.len() {
        if let Some(back) = jump_back(&code[index..]) {
            if back >= index - position && back <= index {
                return true;
            }
        }
    }
    false
}

pub fn has_loop(code: &[u8]) -> bool {
    for index in 0..code.len() {
        if is_in_loop(code, index) {
            return true;
        }
    }
    false
}

/// How far before its own start the first instruction jumps.
fn jump_back(code: &[u8]) -> Option<usize> {
    match *code {
        [0x70..=0x7F | 0xEB, low, ..] if low >= 0x80 => (256 - low as usize).checked_sub(2),
        [0xE9, low, 0xFF, 0xFF, 0xFF, ..] => (256 - low as usize).checked_sub(5),
        [0x0F, 0x80..=0x8F, low, 0xFF, 0xFF, 0xFF, ..] => (256 - low as usize).checked_sub(6),
        _ => None,
    }
}
