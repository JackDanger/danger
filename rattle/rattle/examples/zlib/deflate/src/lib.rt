// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An encoder of deflate streams.

#![total]

mod lazy;
mod links;
mod one_table;
mod passes;
mod planned;
mod prices;
mod two_tables;
mod wide_plan;

use blocks::{Blocks, store};
use bytes::{extend_match, match16};
use planned::Effort;
use std::vec::Zeroable;

/// Whether to call the kernels, which pay only in AVX-512.
#[derive(Clone, Copy)]
pub enum Kernels {
    None,
    Avx512,
}

/// The greatest length and distance of a match.
const LONGEST: usize = 258;
const REACH: usize = 32768;

/// A search makes room for the tokens of so many bytes at a time.
const STRETCH: usize = 1024;

/// A search may leave so many bytes at the end, since it reads ahead.
const TAIL: usize = 17;

fn zeros<T: Zeroable + Copy>(len: usize) -> Vec<T>
    ensures { length result ≡ len }
{
    let mut all = Vec::new();
    all.extend_zeroed(len);
    all
}

/// The factor that hashes the first `len` bytes of a word.
fn factor(len: usize) -> u64
    requires { (1 ≤ len) × (len ≤ 8) }
{
    0x9E37_79B1_85EB_CA87 << (64 - 8 * len)
}

/// The length of the match at `distance`. The first 16 bytes take no branch.
#[inline(always)]
fn match_len(data: &[u8], at: usize, distance: usize) -> usize
    requires { (at + 16 ≤ length data.now) × (distance ≤ at) }
    ensures within { (result ≤ types.LONGEST) × (at + result ≤ length data.now) }
    ensures repeats { specs.Repeats data.now at distance result }
{
    let from = at - distance;
    let len = match16(data, at, from);
    if len < 16 {
        len
    } else {
        extend_match(data, at, from, 16, (data.len() - at).min(LONGEST))
    }
}

/// Finds tokens for all but `TAIL` bytes at most, and returns where they end.
fn search(data: &[u8], level: u8, is_wide: bool, blocks: &mut Blocks) -> usize
    requires { specs.Fresh blocks.old data.now }
    ensures { specs.Passed blocks.old blocks.new (length data.now - types.TAIL) result }
{
    let effort = match level {
        0..=2 => return one_table::search(data, level, is_wide, blocks),
        3 => return two_tables::search(data, blocks),
        4 => return lazy::search(data, 1, blocks),
        5 => return lazy::search(data, 3, blocks),
        6 => Effort {
            keys: (3, 5),
            short_keys: (0, 0),
            long: 8,
            depth: 0,
            cover: 8,
        },
        7 => Effort {
            keys: (3, 5),
            short_keys: (0, 0),
            long: 8,
            depth: 4,
            cover: 16,
        },
        8 => Effort {
            keys: (5, 6),
            short_keys: (3, 4),
            long: 8,
            depth: 4,
            cover: 16,
        },
        9 => Effort {
            keys: (4, 6),
            short_keys: (3, 4),
            long: 4,
            depth: 8,
            cover: 32,
        },
        _ => Effort {
            keys: (4, 5),
            short_keys: (3, 4),
            long: 4,
            depth: 64,
            cover: LONGEST,
        },
    };
    planned::search(data, &effort, is_wide, blocks)
}

/// Gives the stream's length, which may be more than fits.
fn encode(data: &[u8], level: u8, kernels: Kernels, out: &mut [u8]) -> usize
    ensures { result ≤ length out.new → specs.Deflates data.now (take result out.new) }
{
    let is_wide = matches!(kernels, Kernels::Avx512);
    // A short input gets the effort of the next level, since writing its codes takes most of the time.
    let level = if level < 10 && data.len() <= REACH {
        level + 1
    } else {
        level
    };
    // Level 1 ends a block only when it is full, and so it lets fewer tokens wait.
    let apart = match level {
        0..=1 => usize::MAX,
        2 => 8192,
        3..=4 => 2048,
        5..=8 => 1024,
        9 => 512,
        _ => 256,
    };
    let waiting = if level < 2 {
        30 * STRETCH
    } else {
        62 * STRETCH
    };
    let mut blocks = Blocks::new(
        data,
        out,
        data.len().min(waiting) + 2 * STRETCH,
        apart,
        level > 8,
        is_wide,
    );
    let at = search(data, level, is_wide, &mut blocks);
    blocks.reserve(at, data.len() - at);
    blocks.literals(at, data.len());
    blocks.finish()
}

/// Writes a stream for `data` at the start of `out`, and gives its length. `out` needs room for stored blocks, and
/// the rest of it may change. Level 0 only stores, and levels up to 10 take longer and usually give fewer bytes.
/// Those above are the same as 10. Data that doesn't compress is stored.
pub fn deflate(data: &[u8], level: u8, kernels: Kernels, out: &mut [u8]) -> usize
    requires { specs.deflate_bound (length data.now) ≤ length out.old }
    ensures { specs.Deflated data.now out.new result }
{
    if level > 0 {
        let len = encode(data, level, kernels, out);
        if len <= data.len() + 5 * (data.len() / 65535 + 1) {
            return len;
        }
    }
    store(data, out)
}
