// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A prefix code in canonical order (RFC 1951, 3.2.2).

use crate::tables::reversed_byte;

/// All of the code space, in codes of 15 bits.
const WHOLE: u32 = 1 << 15;

#[derive(Drop)]
pub struct Code {
    /// The first `symbols` are the length of each symbol's code. Only contracts read them.
    pub lengths: [u8; 288],
    pub symbols: usize,
    /// How much of the code space the codes up to each length use.
    pub used: [u32; 16],
    /// Where the symbols of each length start in `sorted`.
    pub first: [u16; 17],
    pub sorted: [u16; 288],
    /// The code of each symbol in `sorted`, as it is read.
    pub words: [u16; 288],
}

impl Code {
    pub fn new() -> Code {
        Code {
            lengths: [0; 288],
            symbols: 0,
            used: [0; 16],
            first: [0; 17],
            sorted: [0; 288],
            words: [0; 288],
        }
    }

    /// It sorts the symbols only if the code space has room for them.
    pub fn set(&mut self, lengths: &[u8])
        requires few { length lengths.now ≤ 288 }
        requires short { specs.AllLe 15 lengths.now }
        ensures lengths { specs.lengths_of self.new ≡ lengths.now }
        ensures measured { specs.Measured self.new }
        ensures canonical { specs.used lengths.now 15 ≤ 2 ^ 15 → specs.Canonical self.new }
    {
        bytes::put(&mut self.lengths, 0, lengths);
        self.symbols = lengths.len();

        // A list of the symbols that have a code spares the later loops a long wait on one counter.
        let mut coded = [0u16; 289];
        let mut count = 0;
        let mut symbol = 0;
        'list: while symbol < lengths.len() {
            coded[count] = symbol as u16;
            count += (lengths[symbol] != 0) as usize;
            symbol += 1;
        }

        let mut next = [0u16; 16];
        let mut i = 0;
        'count: while i < count {
            next[lengths[coded[i] as usize] as usize] += 1;
            i += 1;
        }

        let mut used = 0;
        let mut first = (lengths.len() - count) as u16;
        self.used[0] = 0;
        let mut length = 1;
        'sum: while length < 16 {
            let count = next[length];
            self.first[length] = first;
            next[length] = first;
            first += count;
            used += (count as u32) << (15 - length);
            self.used[length] = used;
            length += 1;
        }
        self.first[16] = first;
        if used > WHOLE {
            return;
        }

        let mut i = 0;
        'sort: while i < count {
            let symbol = coded[i];
            let length = lengths[symbol as usize] as usize;
            let k = next[length];
            let rank = (k - self.first[length]) as u32;
            self.sorted[k as usize] = symbol;
            self.words[k as usize] = reverse(
                self.used[length - 1] + (rank << (15 - length)),
            ) as u16;
            next[length] = k + 1;
            i += 1;
        }
    }

    pub fn is_whole(&self) -> bool
        requires { specs.Measured self.now }
        ensures { result ≡ specs.whole (specs.lengths_of self.now) }
    {
        self.used[15] == WHOLE
    }

    pub fn is_lone(&self) -> bool
        requires { specs.Measured self.now }
        ensures { result ≡ specs.lone (specs.lengths_of self.now) }
    {
        self.used[15] == WHOLE / 2 && self.used[1] == WHOLE / 2
    }

    pub fn is_codeless(&self) -> bool
        requires { specs.Measured self.now }
        ensures { result ≡ specs.codeless (specs.lengths_of self.now) }
    {
        self.used[15] == 0
    }

    /// The symbol that `word` starts with and the length of its code, which is 0 if there is none.
    #[inline(never)]
    pub fn find(&self, word: u64) -> (usize, usize)
        requires { specs.Canonical self.now }
        ensures none { result.1 ≡ 0 → (v n : ℕ) → ¬ (specs.At (specs.lengths_of self.now) v n word) }
        ensures some { result.1 ≢ 0 → specs.At (specs.lengths_of self.now) result.0 result.1 word }
    {
        let code = reverse((word & 0x7fff) as u32);
        if code >= self.used[15] {
            return (0, 0);
        }
        let mut length = 15;
        while code < self.used[length - 1] {
            length -= 1;
        }
        let rank = (code - self.used[length - 1]) >> (15 - length);
        (
            self.sorted[self.first[length] as usize + rank as usize] as usize,
            length,
        )
    }
}

/// Reverses 15 bits.
#[inline(always)]
fn reverse(code: u32) -> u32
    requires { code < 2 ^ 15 }
    ensures { result ≡ specs.turn 15 code }
{
    reversed_byte((code & 255) as usize) << 7 | reversed_byte((code >> 8) as usize) >> 1
}
