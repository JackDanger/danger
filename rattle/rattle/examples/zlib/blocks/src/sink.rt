// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bits into bytes, the lowest first.

use crate::spelling::{MOST_BITS, Spelling};
use crate::wide::put_wide;
use bytes::store64;
use common::Target;
use core::marker::Model;

const BUFFER: usize = 16384;

/// A place in a buffer. The bits of a byte that is not full wait in `word`.
#[derive(Clone, Copy)]
pub(crate) struct Cursor {
    pub(crate) at: usize,
    pub(crate) word: u64,
    pub(crate) count: u64,
    ghost few: { count < 8 },
    ghost fits: { word < 2 ^ count },
}

impl Cursor {
    #[inline(always)]
    fn put(&mut self, value: u64, n: u64, buffer: &mut [u8])
        requires fits { value < 2 ^ n }
        requires few { n ≤ types.spelling-MOST_BITS }
        requires room { (self.old.at + 8 ≤ length buffer.old) × (length buffer.old ≤ types.sink-BUFFER) }
        ensures bits {
            specs.written buffer.new self.new.at self.new.word self.new.count
            ≡ specs.written buffer.old self.old.at self.old.word self.old.count ++ specs.lsb n value
        }
        ensures near { self.new.at ≤ self.old.at + 7 }
    {
        let word = self.word | value << self.count;
        let count = self.count + n;
        store64(buffer, self.at, word);
        *self = Cursor {
            at: self.at + (count / 8) as usize,
            word: word >> (count & 56),
            count: count % 8,
        };
    }

    /// Writes up to `most` pairs of tokens from `from` on, while both fit a word and the buffer has room.
    /// Returns where it stopped.
    #[inline(never)]
    fn put_pairs(
        &mut self,
        tokens: &[u32],
        from: usize,
        most: usize,
        s: &Spelling,
        buffer: &mut [u8],
    ) -> usize
        requires inside { from ≤ length tokens.now }
        requires shaped { specs.All specs.IsToken tokens.now }
        requires room { (self.old.at ≤ length buffer.old) × (length buffer.old ≤ types.sink-BUFFER) }
        ensures inside { (from ≤ result) × (result ≤ length tokens.now) }
        ensures bits {
            specs.written buffer.new self.new.at self.new.word self.new.count
            ≡ specs.written buffer.old self.old.at self.old.word self.old.count
              ++ specs.tokens_bits s.now.near.now s.now.far.now (drop from (take result tokens.now))
        }
        ensures coded {
            specs.All (specs.IsCoded s.now.near.now s.now.far.now) (drop from (take result tokens.now))
        }
        ensures room { self.new.at ≤ length buffer.old }
    {
        let (s, mut cursor, mut i) = (*s, *self, from);
        let end = from
            + ((tokens.len() - from) / 2)
                .min((buffer.len() - cursor.at) / 8)
                .min(most)
                * 2;
        'pairs: while i < end {
            let (low, n) = s.spell(tokens[i]);
            let (high, k) = s.spell(tokens[i + 1]);
            if n + k > MOST_BITS {
                break;
            }
            cursor.put(low | high << n, n + k, buffer);
            i += 2;
        }
        *self = cursor;
        i
    }

    /// The same, by sixteen tokens.
    #[inline(always)]
    fn put_turns(&mut self, tokens: &[u32], from: usize, s: &Spelling, buffer: &mut [u8]) -> usize
        requires wide { s.now.is_wide ≡ true }
        requires inside { from ≤ length tokens.now }
        requires shaped { specs.All specs.IsToken tokens.now }
        requires room { (self.old.at ≤ length buffer.old) × (length buffer.old ≤ types.sink-BUFFER) }
        ensures inside { (from ≤ result) × (result ≤ length tokens.now) }
        ensures bits {
            specs.written buffer.new self.new.at self.new.word self.new.count
            ≡ specs.written buffer.old self.old.at self.old.word self.old.count
              ++ specs.tokens_bits s.now.near.now s.now.far.now (drop from (take result tokens.now))
        }
        ensures coded {
            specs.All (specs.IsCoded s.now.near.now s.now.far.now) (drop from (take result tokens.now))
        }
        ensures room { self.new.at ≤ length buffer.old }
    {
        let mut cursor = [self.at as u64, self.word, self.count];
        let done = put_wide(
            tokens.split_at(from).1,
            &s.tables.codes,
            &s.tables.symbols,
            buffer,
            &mut cursor,
        );
        *self = Cursor {
            at: cursor[0] as usize,
            word: cursor[1],
            count: cursor[2],
        };
        from + done
    }
}

/// Moves the `at` bytes in the buffer to `out` if a word doesn't fit after them. Returns how many are left.
#[inline(always)]
fn make_room(buffer: &[u8], at: usize, out: &mut Target) -> usize
    requires { (at ≤ length buffer.now) × (8 ≤ length buffer.now) }
    ensures last { out.new.last ≡ out.old.last }
    ensures same { out.new.bytes ++ take result buffer.now ≡ out.old.bytes ++ take at buffer.now }
    ensures room { result + 8 ≤ length buffer.now }
{
    if at <= buffer.len() - 8 {
        return at;
    }
    out.extend(&buffer[..at]);
    0
}

/// Bits go through a small buffer to `out`.
#[derive(Drop)]
pub(crate) struct Sink<'a> {
    out: Target<'a>,
    buffer: Vec<u8>,
    cursor: Cursor,
    ghost inside: { cursor.at ≤ length buffer },
    ghost sized: { (8 ≤ length buffer) × (length buffer ≤ types.sink-BUFFER) },
}

impl<'a> Model for Sink<'a> {
    ghost Value = { specs.Stream };
    ghost Sink = { λ out buffer cursor. specs.stream out (specs.written buffer cursor.at cursor.word cursor.count) };
    ghost any = { record { last = []; bits = [] } };
}

impl<'a> Sink<'a> {
    pub(crate) fn new(out: &'a mut [u8], expected: usize) -> Sink<'a>
        ensures { (result.last ≡ out.new) × (result.bits ≡ []) }
    {
        let buffer =
            vec![0; if expected < 64 { 64 } else if expected < BUFFER { expected } else { BUFFER }];
        Sink {
            out: Target::new(out),
            buffer,
            cursor: Cursor {
                at: 0,
                word: 0,
                count: 0,
            },
        }
    }

    /// Empties the buffer. It gives the place in the stream, to which `rewind` goes back.
    pub(crate) fn drain(&mut self) -> Cursor
        ensures same { self.new ≡ self.old }
        ensures place { specs.IsPlace self.old.bits result.at result.word result.count }
    {
        let Cursor { at, word, count } = self.cursor;
        self.out.extend(&self.buffer[..at]);
        self.cursor = Cursor { at: 0, word, count };
        Cursor {
            at: self.out.len(),
            word,
            count,
        }
    }

    pub(crate) fn rewind(&mut self, place: Cursor)
        requires { place.at * 8 ≤ length self.old.bits }
        ensures last { self.new.last ≡ self.old.last }
        ensures bits { self.new.bits ≡ take (place.at * 8) self.old.bits ++ specs.lsb place.count place.word }
    {
        self.out.extend(&self.buffer[..self.cursor.at]);
        self.out.truncate(place.at);
        self.cursor = Cursor {
            at: 0,
            word: place.word,
            count: place.count,
        };
    }

    /// Writes the `n` bits of `value`.
    #[inline]
    pub(crate) fn put(&mut self, value: u64, n: u64)
        requires fits { value < 2 ^ n }
        requires few { n ≤ types.spelling-MOST_BITS }
        ensures { self.new ≡ specs.and self.old (specs.lsb n value) }
    {
        let mut cursor = self.cursor;
        cursor.at = make_room(&self.buffer, cursor.at, &mut self.out);
        cursor.put(value, n, &mut self.buffer);
        self.cursor = cursor;
    }

    /// Fills the last byte with zeros.
    pub(crate) fn align(&mut self)
        ensures { self.new ≡ specs.and self.old (specs.padding self.old.bits) }
    {
        self.put(0, (8 - self.cursor.count) % 8);
    }

    pub(crate) fn put_bytes(&mut self, bytes: &[u8])
        requires { length self.old.bits % 8 ≡ 0 }
        ensures { self.new ≡ specs.and self.old (specs.bits bytes.now) }
    {
        self.out.extend(&self.buffer[..self.cursor.at]);
        self.out.extend(bytes);
        self.cursor.at = 0;
    }

    /// Writes the tokens up to the first that has no code. Returns how many.
    pub(crate) fn put_tokens(&mut self, tokens: &[u32], s: &Spelling) -> usize
        requires { specs.All specs.IsToken tokens.now }
        ensures bits {
            self.new
            ≡ specs.and self.old (specs.tokens_bits s.now.near.now s.now.far.now (take result tokens.now))
        }
        ensures coded { specs.All (specs.IsCoded s.now.near.now s.now.far.now) (take result tokens.now) }
    {
        let mut i = 0;
        'tokens: while i < tokens.len() {
            let (bits, n) = s.spell(tokens[i]);
            if n > MOST_BITS {
                break;
            }
            self.put(bits, n);
            // Eight pairs step past the tokens that stopped `put_wide`.
            i = self.cursor.put_pairs(
                tokens,
                i + 1,
                if s.is_wide { 8 } else { BUFFER },
                s,
                &mut self.buffer,
            );
            if s.is_wide {
                i = self.cursor.put_turns(tokens, i, s, &mut self.buffer);
            }
        }
        i
    }

    /// Gives the count of bytes.
    pub(crate) fn finish(self) -> usize
        requires { length self.bits % 8 ≡ 0 }
        ensures { (bytes : List ℕ) × specs.Holds self.last result bytes × (specs.bits bytes ≡ self.bits) }
    {
        let Sink {
            mut out,
            buffer,
            cursor,
        } = self;
        out.extend(&buffer[..cursor.at]);
        out.finish()
    }
}
