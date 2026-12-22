// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that collect, skip or show what an adapter yields, with no proof by hand.

#![total]

use std::fmt::{self, Debug, Formatter};

fn halves(bytes: &[u8]) -> Vec<u8> {
    bytes.iter().filter(|byte| **byte > 1).map(|byte| *byte / 2).collect()
}

fn between(bytes: &[u8]) -> Vec<u8> {
    bytes.iter().filter(|byte| **byte > 1).filter(|byte| **byte < 9).copied().collect()
}

fn numbered(bytes: &[u8]) -> Vec<(usize, u8)> {
    bytes.iter().filter_map(|byte| byte.checked_sub(2)).enumerate().collect()
}

fn nth_large(bytes: &[u8], index: usize) -> Option<&u8> {
    bytes.iter().filter(|byte| **byte > 1).nth(index)
}

fn last_step(end: u32) -> u32 {
    let mut last = 0;
    for it in (0..end).step_by(8) {
        last = it;
    }
    last
}

struct Bytes<'a>(&'a [u8]);

impl Debug for Bytes<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.0).finish()
    }
}

struct Places<'a>(&'a [u8]);

impl Debug for Places<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.0.iter().enumerate()).finish()
    }
}

#[partial]
fn main() -> u8 {
    let bytes = [1, 4, 9, 0, 2];
    let is_right = halves(&bytes) == [2, 4, 1]
        && between(&bytes) == [4, 2]
        && numbered(&bytes) == [(0, 2), (1, 7), (2, 0)]
        && nth_large(&bytes, 2) == Some(&2)
        && nth_large(&bytes, 3) == None
        && last_step(17) == 16
        && format!("{:?} {:?}", Bytes(&[1, 2]), Places(&[7])) == "[1, 2] {0: 7}";
    if is_right { 0 } else { 1 }
}
