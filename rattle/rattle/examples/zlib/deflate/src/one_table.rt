// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fastest search: one table, and either two places at a time or passes.

use crate::passes::Passes;
use crate::{LONGEST, REACH, STRETCH, TAIL, factor, match_len, zeros};
use blocks::Blocks;
use bytes::load64;
use core::mem::replace;

/// Data with so many tokens in 256 bytes has hardly any matches. With none it has 128, as a token holds two literals.
const SPARSE: usize = 121;

/// Data with fewer has long matches.
const DENSE: usize = 32;

/// The high bits choose a slot of the table. The low 32 are the entry, the place plus other bits of the hash,
/// so an entry with another hash seems far away.
#[inline(always)]
pub(crate) fn hash(data: &[u8], at: usize, key: u64) -> u64
    requires { at + 8 ≤ length data.now }
    ensures { result ≡ specs.hash data.now key at }
{
    load64(data, at).wrapping_mul(key).wrapping_add(at as u64)
}

/// The last entry for each slot.
#[derive(Drop)]
pub(crate) struct Table<'a> {
    pub(crate) key: u64,
    shift: u32,
    entries: &'a mut [u32],
    ghost sized: { (shift < 64) × (2 ^ (64 - shift) ≤ length entries.old) },
}

impl<'a> Table<'a> {
    /// A copy that a loop can keep in registers.
    #[inline(always)]
    pub(crate) fn reborrow(&mut self) -> Table {
        Table {
            key: self.key,
            shift: self.shift,
            entries: self.entries,
        }
    }

    /// Notes a hash, and returns how far back the last place with it is.
    #[inline(always)]
    pub(crate) fn swap(&mut self, hash: u64) -> u32 {
        let (slot, new) = ((hash >> self.shift) as usize, (hash & 0xffff_ffff) as u32);
        let old = self.entries[slot];
        self.entries[slot] = new;
        new.wrapping_sub(old)
    }

    #[inline(always)]
    fn note(&mut self, data: &[u8], at: usize) -> usize
        requires { at + 8 ≤ length data.now }
    {
        self.swap(hash(data, at, self.key)) as usize
    }

    /// Fills it thinly after its key has changed.
    fn note_window(&mut self, data: &[u8], to: usize)
        requires { to + 8 ≤ length data.now }
    {
        let mut at = to - to.min(REACH);
        'places: while at < to {
            self.note(data, at);
            at += 4;
        }
    }
}

/// Finds tokens from `at` to `stop` or beyond, and returns where they end. The next two places are noted
/// before these two are decided. It tries two places in each step of 2 or 8.
#[inline(never)]
fn by_pairs<const STEP: usize>(
    data: &[u8],
    mut at: usize,
    stop: usize,
    table: &mut Table,
    blocks: &mut Blocks,
) -> usize
    requires ready { specs.Ready blocks.old data.now at (stop + 3) }
    requires inside { (at ≤ stop) × (stop + types.TAIL ≤ length data.now) }
    requires step { (STEP ≡ 2) ⊎ (STEP ≡ 8) }
    ensures { specs.Passed blocks.old blocks.new stop result }
{
    let mut table = table.reborrow();
    table.note(data, at.max(1) - 1);
    let (mut one, mut two) = (table.note(data, at), table.note(data, at + 1));
    'places: while at < stop {
        let (more, distance) = ((one >= REACH) as usize, if one < REACH { one } else { two });
        (one, two) = (table.note(data, at + STEP), table.note(data, at + STEP + 1));
        let place = at + more;
        // The second test says that the distance is from 1 to `place`.
        if distance < REACH && place.wrapping_sub(distance) < place {
            let len = match_len(data, place, distance);
            if len >= 4 {
                let byte = data[at];
                at = place + len;
                if at < stop {
                    table.note(data, at - 1);
                    (one, two) = (table.note(data, at), table.note(data, at + 1));
                    // The match may go on, though its places weren't noted.
                    if len == LONGEST {
                        one = distance;
                    }
                }
                blocks.literal_if(byte, more as u32);
                blocks.repeat(distance, len);
                continue;
            }
        }
        blocks.pair(data[at], data[at + 1], 1);
        if STEP == 8 {
            blocks.pair(data[at + 2], data[at + 3], 1);
            blocks.pair(data[at + 4], data[at + 5], 1);
            blocks.pair(data[at + 6], data[at + 7], 1);
        }
        at += STEP;
    }
    at
}

/// Data with few tokens in 256 bytes gets a longer key.
fn key_len(rate: usize, was: usize, level: u8) -> usize
    ensures { (5 ≤ result) × (result ≤ 7) }
{
    let (for_five, for_six) = (
        if was == 5 { 56 } else { 70 },
        if was == 7 { 37 } else { 28 },
    );
    if level > 1 && rate > for_five {
        5
    } else if rate > for_six {
        6
    } else {
        7
    }
}

pub(crate) fn search(data: &[u8], level: u8, is_wide: bool, blocks: &mut Blocks) -> usize
    requires { specs.Fresh blocks.old data.now }
    ensures { specs.Passed blocks.old blocks.new (length data.now - types.TAIL) result }
{
    let (shift, size) = match data.len() {
        0..=2048 => (53, 2048),
        2049..=8192 => (51, 8192),
        _ => if level < 2 { (50, 16384) } else { (49, 32768) },
    };
    let (mut entries, mut len) = (zeros(size), if data.len() <= REACH { 5 } else { 6 });
    let mut table = Table {
        key: factor(len),
        shift,
        entries: &mut entries,
    };
    // `begun` is where the stretch starts that the passes have begun, or 0.
    let (mut passes, mut begun) = (
        if is_wide && data.len() > REACH {
            Some(Passes::new())
        } else {
            None
        },
        0,
    );
    // `rate` is that of the last stretch, and `rates` adds up about the last eight.
    let (mut at, mut since, mut tokens, mut rate, mut rates) = (0, 0, 0usize, 0, 0usize);
    let mut is_sparse = false;
    'stretches: while data.len() - at > TAIL {
        if at - since >= REACH {
            let was = len;
            len = key_len(tokens.wrapping_mul(256) / (at - since), was, level);
            if len != was {
                table.key = factor(len);
                table.note_window(data, at);
            }
            (since, tokens) = (at, 0);
        }
        // `Blocks::run` writes nine tokens.
        blocks.reserve(at, STRETCH + 9);
        // Long steps miss most distances, so a few short ones come between them.
        is_sparse = rate >= SPARSE && !is_sparse;
        let most = if is_sparse {
            256
        } else if rate >= SPARSE {
            16
        } else {
            STRETCH
        };
        let (from, room, stop) = (at, blocks.room(), at + (data.len() - at - TAIL).min(most));
        // Passes look up every place, which doesn't pay where matches are long or there are hardly any.
        let in_passes = rates >= 8 * DENSE
            && rate < SPARSE
            && at > REACH
            && data.len() - at > 3 * STRETCH;
        let mut start = replace(&mut begun, 0);
        match &mut passes {
            Some(passes) if in_passes || start > 0 => {
                if start == 0 {
                    passes.begin(data, at, &mut table);
                    start = at;
                }
                at = passes.finish(data, start, at, in_passes, &mut table, blocks);
                if in_passes {
                    begun = start + STRETCH;
                }
            }
            _ if is_sparse => at = by_pairs::<8>(data, at, stop, &mut table, blocks),
            _ => at = by_pairs::<2>(data, at, stop, &mut table, blocks),
        }
        let found = room.wrapping_sub(blocks.room());
        rate = found.wrapping_mul(256) / (at - from);
        (tokens, rates) = (
            tokens.wrapping_add(found),
            (rates - rates / 8).wrapping_add(rate),
        );
    }
    at
}
