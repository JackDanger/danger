// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search by two tables that keep the last place of each hash.

use crate::{REACH, STRETCH, TAIL, factor, match_len, zeros};
use blocks::Blocks;
use bytes::load64;

/// Notes a place, and returns how far back the last one with its hash is, less 1. An entry is the place plus
/// other bits of the hash, so one with another hash seems far away.
#[inline(always)]
fn note(data: &[u8], at: usize, factor: u64, table: &mut [u32]) -> usize
    requires { (at + 8 ≤ length data.now) × (0 < length table.old) }
{
    let hash = load64(data, at).wrapping_mul(factor);
    let slot = (hash >> 49) as usize & (table.len() - 1);
    let (old, new) = (
        table[slot],
        ((hash >> 16).wrapping_add(at as u64) & 0xffff_ffff) as u32,
    );
    table[slot] = new.wrapping_add(1);
    new.wrapping_sub(old) as usize
}

/// Notes a place and the one before it.
#[inline(always)]
fn note_two(data: &[u8], at: usize, factor: u64, table: &mut [u32])
    requires { (1 ≤ at) × (at + 8 ≤ length data.now) × (0 < length table.old) }
{
    note(data, at - 1, factor, table);
    note(data, at, factor, table);
}

/// Finds tokens from `at` to `stop` or beyond, and returns where they end. The table of longer keys goes first,
/// and a short match gives way to a longer one at the next place.
#[inline(never)]
fn stretch(
    data: &[u8],
    mut at: usize,
    stop: usize,
    key: u64,
    long_key: u64,
    table: &mut [u32],
    longs: &mut [u32],
    blocks: &mut Blocks,
) -> usize
    requires ready { specs.Ready blocks.old data.now at (stop + 1) }
    requires inside { (at ≤ stop) × (stop + types.TAIL ≤ length data.now) }
    requires tables { (0 < length table.old) × (0 < length longs.old) }
    ensures { specs.Passed blocks.old blocks.new stop result }
{
    let end = data.len();
    'places: while at < stop {
        let (short, long) = (note(data, at, key, table), note(data, at, long_key, longs));
        let mut back = if long < REACH { long } else { short };
        if back < REACH && back < at {
            let mut len = match_len(data, at, back + 1);
            let next = note(data, at + 1, long_key, longs);
            if (next < REACH) & (next != back) & (len < 32) && next <= at {
                let more = match_len(data, at + 1, next + 1);
                if more > len {
                    blocks.literal(data[at]);
                    (at, back, len) = (at + 1, next, more);
                    note(data, at, key, table);
                }
            }
            if len >= 3 {
                blocks.repeat(back + 1, len);
                if end - at - len >= 8 {
                    note_two(data, at + 2, key, table);
                    note_two(data, at + len - 1, key, table);
                    note_two(data, at + 3, long_key, longs);
                    note_two(data, at + len - 2, long_key, longs);
                    note(data, at + len - 1, long_key, longs);
                }
                at += len;
                continue;
            }
        }
        blocks.literal(data[at]);
        at += 1;
    }
    at
}

/// Fills a table anew after its key has changed.
fn note_window(data: &[u8], to: usize, factor: u64, table: &mut [u32])
    requires { (to + 8 ≤ length data.now) × (0 < length table.old) }
{
    let mut at = to - to.min(REACH);
    'places: while at < to {
        note(data, at, factor, table);
        at += 1;
    }
}

/// Data with fewer tokens in 256 bytes than these gets longer keys.
static RATES: [usize; 3] = [110, 70, 33];

pub(crate) fn search(data: &[u8], blocks: &mut Blocks) -> usize
    requires { specs.Fresh blocks.old data.now }
    ensures { specs.Passed blocks.old blocks.new (length data.now - types.TAIL) result }
{
    let mut size = 256;
    'sizes: while size < REACH && size < data.len() {
        size *= 2;
    }
    let (mut table, mut longs) = (zeros(size), zeros(size));
    // A key has 3 + class bytes, and the class follows the data.
    let (mut at, mut since, mut tokens, mut class) = (0, 0, 0usize, 1);
    'stretches: while data.len() - at > TAIL {
        let was = class;
        if at - since >= REACH {
            let rate = tokens.wrapping_mul(256) / (at - since);
            if class > 0 && rate > RATES[class - 1] + RATES[class - 1] / 8 {
                class -= 1;
            } else if class < 3 && rate < RATES[class] - RATES[class] / 8 {
                class += 1;
            }
            (since, tokens) = (at, 0);
        }
        let len = 3 + class;
        let (key, long_key) = (factor(len), factor((2 * len - 1).min(8)));
        if class != was {
            note_window(data, at, key, &mut table);
            note_window(data, at, long_key, &mut longs);
        }
        let stop = at + (data.len() - at - TAIL).min(STRETCH);
        blocks.reserve(at, stop - at + 1);
        let room = blocks.room();
        at = stretch(
            data, at, stop, key, long_key, &mut table, &mut longs, blocks,
        );
        tokens = tokens.wrapping_add(room).wrapping_sub(blocks.room());
    }
    at
}
