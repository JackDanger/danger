// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The header of a dynamic block (RFC 1951, 3.2.7).

use common::Bits;
use crate::table::{Numbers, Table};
use crate::tables::Tables;

static ORDER: [u8; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];
static RUN_BASES: [u16; 19] = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 11];
static RUN_EXTRAS: [u8; 19] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 7];

#[inline(always)]
fn runs() -> Numbers
    ensures { (result.bases.now ≡ specs.run_bases) × (result.extras.now ≡ specs.run_extras) }
{
    Numbers {
        bases: &RUN_BASES,
        extras: &RUN_EXTRAS,
    }
}

/// The lengths of the code length code.
fn first_lengths(input: &[u8], mut bits: Bits, count: usize) -> Option<(Bits, [u8; 19])>
    requires reads { specs.Reads input.now bits 0 }
    requires few { count ≤ 19 }
    ensures { specs.ReadsTriples input.now bits count result }
{
    let mut lengths = [0; 19];
    let mut i = 0;
    while i < count {
        bits = bits.fill(input);
        if bits.count < 3 {
            return None;
        }
        lengths[ORDER[i] as usize] = (bits.word & 7) as u8;
        bits = bits.skip(3);
        i += 1;
    }
    Some((bits, lengths))
}

const ROOM: usize = 286 + 30 + 8;

/// Each run writes eight lengths. A longer one is of zeros, which are there already.
fn read_lengths(
    input: &[u8],
    mut bits: Bits,
    table: &Table,
    total: usize,
    lengths: &mut [u8; ROOM],
) -> Option<Bits>
    requires reads { specs.Reads input.now bits 0 }
    requires table { specs.HasNumbers table.now specs.run_bases specs.run_extras }
    requires symbols { length (specs.lengths_of table.now.code) ≡ 19 }
    requires few { total ≤ 286 + 30 }
    requires zeros { specs.AllLe 0 lengths.old }
    ensures { specs.ReadsLengths input.now bits (specs.lengths_of table.now.code) total (take total lengths.new) result }
{
    let mut filled = 0;
    let mut last = 0;
    while filled < total {
        bits = bits.fill(input);
        let (step, taken) = table.number(runs(), bits)?;
        let (symbol, run) = (step.count, step.number(bits.word));
        if taken as u64 > bits.count || (symbol == 16 && filled == 0) || run > total - filled {
            return None;
        }
        bits = bits.skip(taken as u64);
        last = if symbol < 16 {
            symbol as u64
        } else if symbol == 16 {
            last
        } else {
            0
        };
        bytes::store64(lengths, filled, last * 0x0101_0101_0101_0101);
        filled += run;
    }
    Some(bits)
}

pub fn header(input: &[u8], bits: Bits, tables: &mut Tables) -> Option<Bits>
    requires reads { specs.Reads input.now bits 0 }
    requires kept { specs.Kept tables.old }
    ensures kept { specs.Kept tables.new }
    ensures read { specs.ReadsHeader input.now bits tables.new result }
{
    let bits = bits.fill(input);
    if bits.count < 14 {
        return None;
    }
    let literals = (bits.word & 31) as usize + 257;
    let distances = (bits.word >> 5 & 31) as usize + 1;
    if literals > 286 || distances > 30 {
        return None;
    }
    let (bits, first) = first_lengths(input, bits.skip(14), (bits.word >> 10 & 15) as usize + 4)?;

    tables.back.code.set(&first);
    if !tables.back.code.is_whole() {
        return None;
    }
    tables.back.fill(runs(), 7);
    let mut lengths = [0; ROOM];
    let bits = read_lengths(
        input,
        bits,
        &tables.back,
        literals + distances,
        &mut lengths,
    )?;

    let (main, back) = lengths.split_at(literals + distances).0.split_at(literals);
    // The end of the block comes once, so the length of its code tells how large a table the block repays.
    if tables.set(main, back, (main[256] as usize).saturating_sub(1)) {
        Some(bits)
    } else {
        None
    }
}
