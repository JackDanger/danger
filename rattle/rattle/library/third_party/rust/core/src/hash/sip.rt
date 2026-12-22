// Modified by Anthropic, 2026-12-14

//! SipHash-1-3.
//! This is adapted from `DefaultHasher` in the earlier Rattle's core.

use crate::hash::Hasher;
use crate::hash::fold::read_u64;
use crate::intrinsics::wrapping_add;

#[derive(Clone, Copy)]
pub struct DefaultHasher {
    v0: u64,
    v1: u64,
    v2: u64,
    v3: u64,
    /// The bytes since the last whole word, the first of them lowest.
    tail: u64,
    /// How many bytes were written, modulo 2^64.
    length: u64,
}

impl DefaultHasher {
    #[inline]
    pub fn new() -> DefaultHasher {
        DefaultHasher::new_with_keys(0, 0)
    }

    #[inline]
    pub fn new_with_keys(key0: u64, key1: u64) -> DefaultHasher {
        DefaultHasher {
            v0: key0 ^ 0x736f_6d65_7073_6575,
            v1: key1 ^ 0x646f_7261_6e64_6f6d,
            v2: key0 ^ 0x6c79_6765_6e65_7261,
            v3: key1 ^ 0x7465_6462_7974_6573,
            tail: 0,
            length: 0,
        }
    }

    /// One round. With a word of 0, it only stirs the state.
    fn write_word(&mut self, word: u64) {
        let v1 = self.v1;
        let v3 = self.v3 ^ word;

        let v0 = wrapping_add(self.v0, v1);
        let v2 = wrapping_add(self.v2, v3);
        let v1 = (v1 << 13 | v1 >> 51) ^ v0;
        let v3 = (v3 << 16 | v3 >> 48) ^ v2;
        let v0 = v0 << 32 | v0 >> 32;

        let v2 = wrapping_add(v2, v1);
        let v0 = wrapping_add(v0, v3);
        self.v1 = (v1 << 17 | v1 >> 47) ^ v2;
        self.v3 = (v3 << 21 | v3 >> 43) ^ v0;
        self.v2 = v2 << 32 | v2 >> 32;
        self.v0 = v0 ^ word;
    }

    fn write_byte(&mut self, byte: u8) {
        self.tail |= (byte as u64) << (8 * (self.length & 7));
        self.length = wrapping_add(self.length, 1);
        if self.length & 7 == 0 {
            self.write_word(self.tail);
            self.tail = 0;
        }
    }
}

impl Default for DefaultHasher {
    #[inline]
    fn default() -> DefaultHasher {
        DefaultHasher::new()
    }
}

impl Hasher for DefaultHasher {
    fn finish(&self) -> u64 {
        let mut last = *self;
        last.write_word((self.length & 0xff) << 56 | self.tail);
        last.v2 ^= 0xff;
        last.write_word(0);
        last.write_word(0);
        last.write_word(0);
        last.v0 ^ last.v1 ^ last.v2 ^ last.v3
    }

    fn write(&mut self, bytes: &[u8]) {
        let len = bytes.len();

        let mut at = 0;
        while at < len && self.length & 7 != 0 {
            self.write_byte(bytes[at]);
            at += 1;
        }
        while len - at >= 8 {
            self.write_word(read_u64(bytes, at + 8));
            self.length = wrapping_add(self.length, 8);
            at += 8;
        }
        while at < len {
            self.write_byte(bytes[at]);
            at += 1;
        }
    }
}
