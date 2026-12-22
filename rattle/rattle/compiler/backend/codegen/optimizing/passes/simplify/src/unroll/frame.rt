// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of the frame that a loop's trial run knows, such as the state of an iterator.

use machine::Width;
use support::word;

/// Stands for the address of the area.
pub const AREA: u64 = 0x7000_0000_0000;

const WORDS: usize = 32;

/// A word of no bytes is a free row.
#[derive(Clone, Copy)]
pub struct Word {
    pub at: u64,
    pub len: u32,
    pub number: u64,
}

#[derive(Drop)]
pub struct Frame {
    pub words: [Word; WORDS],
}

impl Frame {
    pub fn clear(&mut self) {
        for k in 0..WORDS {
            self.words[k].len = 0;
        }
    }

    pub fn load(&self, w: Width, at: u64) -> Option<u64> {
        for k in 0..WORDS {
            let it = self.words[k];
            if it.at == at && it.len == word::bytes(w) {
                return Some(it.number);
            }
        }
        None
    }

    /// Forgets the words that share a byte with these.
    pub fn spoil(&mut self, at: u64, len: u32) {
        for k in 0..WORDS {
            let it = self.words[k];
            if at < word::add(it.at, it.len as u64) && it.at < word::add(at, len as u64) {
                self.words[k].len = 0;
            }
        }
    }

    /// The bytes have been spoiled.
    pub fn keep(&mut self, w: Width, at: u64, bits: u64) {
        for k in 0..WORDS {
            if self.words[k].len == 0 {
                self.words[k] = Word {
                    at,
                    len: word::bytes(w),
                    number: word::low(w, bits),
                };
                return;
            }
        }
    }
}
