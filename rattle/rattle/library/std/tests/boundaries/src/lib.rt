// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a search gives may be used as a position, with no proof by hand.

#![total]

pub fn from_match(text: &str) -> &str {
    match text.find(' ') {
        Some(at) => &text[at..],
        None => text,
    }
}

pub fn after_match(text: &str) -> &str {
    match text.find("ab") {
        Some(at) => &text[at + 2..],
        None => text,
    }
}

pub fn after_last_match(text: &str) -> &str {
    match text.rfind('/') {
        Some(at) => &text[at + 1..],
        None => text,
    }
}

pub fn cut_at_match(text: &mut String) {
    if let Some(at) = text.find(' ') {
        text.truncate(at);
    }
}

pub fn from_second(text: &str) -> &str {
    match text.char_indices().nth(1) {
        Some((at, _)) => &text[at..],
        None => text,
    }
}

pub fn after_first(text: &str) -> &str {
    match text.chars().next() {
        Some(first) => &text[first.len_utf8()..],
        None => text,
    }
}

pub fn before_last(text: &str) -> &str {
    match text.chars().next_back() {
        Some(last) => &text[..text.len() - last.len_utf8()],
        None => text,
    }
}

pub fn first_zero(bytes: &[u8]) -> u8 {
    match bytes.iter().position(|byte| *byte == 0) {
        Some(at) => bytes[at],
        None => 0,
    }
}

pub fn last_zero(bytes: &[u8]) -> u8 {
    match bytes.iter().rposition(|byte| *byte == 0) {
        Some(at) => bytes[at],
        None => 0,
    }
}

pub fn popped(bytes: &mut Vec<u8>) -> u8 {
    if bytes.is_empty() { 0 } else { bytes.pop().unwrap() }
}
