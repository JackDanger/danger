// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counting what an adapter yields ends, and doesn't panic, with no proof by hand.

#![total]
#![never_panics]

pub fn kept(bytes: &[u8], wanted: u8) -> usize {
    bytes.iter().filter(|byte| **byte == wanted).count()
}

pub fn kept_of_first(bytes: &[u8], most: usize) -> usize {
    bytes.iter().take(most).filter(|byte| **byte > 1).count()
}

pub fn kept_backward(bytes: &[u8]) -> usize {
    bytes.iter().rev().take_while(|byte| **byte > 1).count()
}

pub fn leading(text: &str) -> usize {
    text.bytes().take_while(|byte| *byte == 32).count()
}

pub fn mapped(bytes: &[u8]) -> usize {
    bytes.iter().filter(|byte| **byte > 1).map(|byte| *byte).count()
}

pub fn some(bytes: &[u8]) -> usize {
    bytes.iter().filter_map(|byte| byte.checked_sub(5)).count()
}

pub fn after_leading(bytes: &[u8]) -> bool {
    bytes.iter().skip_while(|byte| **byte == 0).any(|byte| *byte == 0)
}
