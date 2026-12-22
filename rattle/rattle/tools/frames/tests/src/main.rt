// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function has a constant of its own, and `stacks` lists where each has to be found.

#![targets("x86_64-linux")]
#![dialect(Rust)]

use std::hint::black_box;

#[inline(always)]
fn scramble(word: u64) -> u64 {
    (word >> 3) ^ 0xabc001
}

#[inline(always)]
fn small(word: u64) -> Option<u64> {
    if word == 0xabc002 {
        None
    } else {
        Some(scramble(word))
    }
}

#[inline(always)]
fn mark(word: &mut u64) {
    *word |= 0xabc003;
}

#[inline(always)]
fn step(word: &mut u64, sum: u64) -> Option<u64> {
    let next = small(sum ^ *word)?;
    mark(word);
    Some(next)
}

#[inline(never)]
fn walk(words: &mut [u64]) -> u64 {
    let mut sum = scramble(words.len() as u64);
    for word in words {
        sum = step(word, sum).unwrap_or(sum >> 1) & 0xabc004;
    }
    sum
}

fn main() -> u8 {
    let mut words = [1, 2, 3];
    walk(black_box(&mut words[..])) as u8
}
