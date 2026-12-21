// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For each place of the input, the last place before it whose first bytes have the same hash.

use crate::zeros;
use bytes::load64;

/// So many links from a multiple of it on lie in a row.
pub(crate) const PART: usize = 4096;

/// A place is kept as its low 16 bits. What is found here has to be compared with the input.
#[derive(Drop)]
pub(crate) struct Links {
    heads: Vec<u16>,
    shift: u32,
    factor: u64,
    /// The first place that has no link yet.
    pub(crate) next: usize,
    earlier: Vec<u16>,
    mask: usize,
    ghost sized: { (shift < 64) × (length heads ≡ 2 ^ (64 - shift)) × (mask + types.links-PART < length earlier) },
}

impl Links {
    /// Sized for an input of `len` bytes.
    pub(crate) fn new(len: usize) -> Links {
        let (bits, size) = match len {
            0..=2048 => (12, 1 << 12),
            2049..=16384 => (15, 1 << 15),
            16385..=262144 => (16, 1 << 16),
            _ => (17, 1 << 17),
        };
        let places = size.min(65536);
        let (heads, earlier) = (zeros(size), zeros(places + PART));
        Links {
            heads,
            shift: 64 - bits,
            factor: 0,
            next: 0,
            earlier,
            mask: places - 1,
        }
    }

    /// Links the places from `from` to `to` by their first `key` bytes.
    #[inline(never)]
    pub(crate) fn add(&mut self, data: &[u8], mut from: usize, to: usize, key: u32)
        requires { to + 8 ≤ length data.now }
    {
        // A product's bits depend only on the bits of the factors that are not above them.
        let factor = 0x9e37_79b1_85eb_ca87u64.wrapping_shl(key.wrapping_mul(8).wrapping_neg());
        'rows: while from < to {
            let count = (to - from).min(PART - from % PART);
            self.add_row(data, from, count, factor);
            from += count;
        }
    }

    /// The same for `count` places, whose links have to lie in a row.
    #[inline(always)]
    fn add_row(&mut self, data: &[u8], from: usize, count: usize, factor: u64)
        requires { (count ≤ types.links-PART) × (from + count + 8 ≤ length data.now) }
    {
        let (shift, mut i) = (self.shift, 0);
        let (heads, earlier) = (
            self.heads.as_mut_slice(),
            self.earlier.split_at_mut(from & self.mask).1,
        );
        'places: while i < count {
            let slot = (load64(data, from + i).wrapping_mul(factor) >> shift) as usize;
            earlier[i] = heads[slot];
            heads[slot] = (from + i & 0xffff) as u16;
            i += 1;
        }
        (self.next, self.factor) = (from + count, factor);
    }

    /// Links 16 more places, if `data` has 8 bytes after them. It fills the time that other work waits.
    #[inline(always)]
    pub(crate) fn add_some(&mut self, data: &[u8]) {
        if self.next < data.len().saturating_sub(23) {
            self.add_row(data, self.next, 16, self.factor);
        }
    }

    #[inline(always)]
    pub(crate) fn before(&self, place: usize) -> usize
        ensures { result ≤ 65535 }
    {
        self.earlier[place & self.mask] as usize
    }

    /// How many links to try from `from` to `to`. Where all are short, a long match lies many links back.
    pub(crate) fn depth(&self, from: usize, to: usize, usual: usize) -> usize
        requires { from ≤ to }
    {
        let mut at = to;
        'samples: while at - from > 61 {
            at -= 61;
            if at.wrapping_sub(self.before(at)) & 0xffff > 128 {
                return usual;
            }
        }
        64
    }

    /// The links of the part that starts at `from`.
    pub(crate) fn part(&self, from: usize) -> &[u16]
        ensures { types.links-PART ≤ length result.now }
    {
        self.earlier.split_at(from & self.mask).1
    }
}
