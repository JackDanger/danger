// Modified by Anthropic, 2026-12-13

//! Bits into bytes, the lowest first.

use crate::spelling::{MOST_BITS, Spelling};
use bytes::store64;
use common::Target;
use core::marker::Model;

const BUFFER: usize = 16384;

/// A place in a buffer. The bits of a byte that is not full wait in `word`.
#[derive(Clone, Copy)]
struct Cursor {
    at: usize,
    word: u64,
    count: u64,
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

    /// Writes tokens from `from` on, two at a time, while both fit a word and the buffer has room.
    /// Returns where it stopped.
    #[inline(never)]
    fn put_pairs(&mut self, tokens: &[u32], from: usize, s: &Spelling, buffer: &mut [u8]) -> usize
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
        let end = from + ((tokens.len() - from) / 2).min((buffer.len() - cursor.at) / 8) * 2;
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
}

/// Moves the `at` bytes in the buffer to `out` if a word doesn't fit after them. Returns how many are left.
#[inline(always)]
fn make_room(buffer: &[u8], at: usize, out: &mut Target) -> usize
    requires { (at ≤ length buffer.now) × (8 ≤ length buffer.now) }
    ensures same { out.new.bytes ++ take result buffer.now ≡ out.old.bytes ++ take at buffer.now }
    ensures room { (result + 8 ≤ length buffer.now) × (out.new.last ≡ out.old.last) }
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
    ghost Sink = {
        λ out buffer cursor. specs.stream out.last out.bytes (specs.written buffer cursor.at cursor.word cursor.count)
    };
    ghost any = { specs.stream [] [] [] };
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

    /// Starts the stream again.
    pub(crate) fn clear(&mut self)
        ensures { (self.new.last ≡ self.old.last) × (self.new.bits ≡ []) }
    {
        self.out.truncate(0);
        self.cursor = Cursor {
            at: 0,
            word: 0,
            count: 0,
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
            i = self.cursor.put_pairs(tokens, i + 1, s, &mut self.buffer);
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
