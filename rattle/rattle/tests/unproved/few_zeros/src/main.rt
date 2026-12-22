// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A wrong `Zeroable` gives a wrong vector, but nothing is written outside it.

use std::vec::Zeroable;

#[derive(Clone, Copy)]
struct Word(u64);

impl Zeroable for Word {
    fn zeroed() -> Word {
        Word(0)
    }

    fn zeroed_vec(_len: usize) -> Vec<Word> {
        Vec::new()
    }
}

fn main() -> u8 {
    let mut words = vec![Word(1); 100];
    words.extend_zeroed(100_000);
    words.len() as u8
}
