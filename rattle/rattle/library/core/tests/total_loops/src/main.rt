// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that run iterators, with no proof by hand.
#![total]

fn are_small(bytes: &[u8]) -> bool {
    bytes.iter().all(|byte| *byte < 9)
}

fn last_zero(bytes: &[u8]) -> Option<usize> {
    bytes.iter().rev().position(|byte| *byte == 0)
}

fn differ(left: &[u8], right: &[u8]) -> bool {
    left.iter().zip(right.iter()).any(|(a, b)| *a != *b)
}

fn mixed(end: u32) -> u32 {
    (0..=end).map(|it| it / 2).fold(0, |so_far, it| so_far ^ it)
}

fn greatest_even(bytes: &[u8]) -> Option<u8> {
    bytes.iter().copied().filter(|byte| *byte % 2 == 0).max()
}

/// Only a call of `len` tells a proof that a text is finite.
fn has_space(text: &str) -> bool {
    text.len() != 0 && text.chars().any(|it| it == ' ')
}

fn all_ok(bytes: &[u8]) -> Result<(), u8> {
    bytes.iter().map(|byte| if *byte < 9 { Ok(()) } else { Err(*byte) }).collect()
}

fn all_some(bytes: &[u8]) -> Option<()> {
    bytes.iter().map(|byte| if *byte < 9 { Some(()) } else { None }).collect()
}

fn least_odd(bytes: &[u8]) -> Option<u8> {
    bytes.iter().copied().min_by_key(|byte| *byte % 2)
}

fn most_odd(bytes: &[u8]) -> Option<u8> {
    bytes.iter().copied().max_by_key(|byte| *byte % 2)
}

fn has_seven(bytes: [u8; 3]) -> bool {
    bytes.into_iter().rev().any(|byte| byte == 7)
}

fn has_space_at(text: &str, at: usize) -> bool {
    text.len() != 0 && text.char_indices().any(|it| it.0 == at && it.1 == ' ')
}

fn has_pair(bytes: &[u8]) -> bool {
    bytes.windows(2).any(|pair| pair.len() == 2)
}

fn has_short_chunk(bytes: &[u8]) -> bool {
    bytes.chunks(2).any(|chunk| chunk.len() == 1)
}

fn has_whole_chunk(bytes: &[u8]) -> bool {
    bytes.chunks_exact(2).any(|chunk| chunk.len() == 2)
}

fn starts_with_four(bytes: &[u8]) -> bool {
    bytes.iter().take_while(|byte| **byte != 0).any(|byte| *byte == 4)
}

fn has_zero(bytes: &[u8]) -> bool {
    bytes.iter().peekable().any(|byte| *byte == 0)
}

fn has_zero_at_one(bytes: &[u8]) -> bool {
    bytes.iter().enumerate().rev().any(|it| it.0 == 1 && *it.1 == 0)
}

/// This has no goal, though the iterator may be endless.
#[partial]
#[never_panics]
fn first_zero<I: Iterator<Item = u8>>(items: &mut I) -> Option<usize> {
    items.position(|it| it == 0)
}

fn collects(bytes: &[u8]) -> bool {
    all_ok(bytes).is_ok()
        && all_some(bytes).is_some()
        && matches!(least_odd(bytes), Some(4))
        && matches!(most_odd(bytes), Some(7))
}

fn adapts(bytes: &[u8]) -> bool {
    has_seven([4, 0, 7])
        && has_space_at("a b", 1)
        && has_pair(bytes)
        && has_short_chunk(bytes)
        && has_whole_chunk(bytes)
        && starts_with_four(bytes)
        && has_zero(bytes)
        && has_zero_at_one(bytes)
}

fn main() -> u8 {
    let (bytes, others) = ([4, 0, 7], [4, 0, 8]);
    let is_right = are_small(&bytes)
        && matches!(last_zero(&bytes), Some(1))
        && differ(&bytes, &others)
        && mixed(4) == 2
        && matches!(greatest_even(&bytes), Some(4))
        && has_space("a b");
    if is_right && collects(&bytes) && adapts(&bytes) { 0 } else { 1 }
}
