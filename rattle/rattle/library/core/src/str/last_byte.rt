// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A search for a character's bytes. It looks for the last one, since neighboring letters share the others.
//!
//! Positions are as in `two_way`.

use crate::slice::words::{first_place, last_place};
use crate::third_party::memchr::two_way::match_end;

/// The needle's first position from `start` on.
pub(super) fn find(text: &[u8], needle: &[u8], start: usize) -> Option<usize>
    requires { 0 < length needle.now × start ≤ length text.now }
    ensures { specs.two_way.Finds false text.now needle.now start result }
{
    let (text_len, before) = (text.len(), needle.len() - 1);
    let last = needle[before];
    let mut position = start;
    while before < text_len - position {
        let place = first_place(last, text, position + before)?;
        position = place - before;
        let matched = match_end(text, needle, position, 0, before, false);
        if matched >= before {
            return Some(position);
        }
        position += 1;
    }
    None
}

/// The same, reading from the end.
pub(super) fn find_back(text: &[u8], needle: &[u8], start: usize) -> Option<usize>
    requires { 0 < length needle.now × start ≤ length text.now }
    ensures { specs.two_way.Finds true text.now needle.now start result }
{
    let (text_len, len) = (text.len(), needle.len());
    let last = needle[len - 1];
    let mut position = start;
    loop {
        let place = last_place(last, text, text_len - position)?;
        if place + 1 < len {
            return None;
        }
        position = text_len - 1 - place;
        let matched = match_end(text, needle, position, 1, len, true);
        if matched >= len {
            return Some(position);
        }
        position += 1;
    }
}
