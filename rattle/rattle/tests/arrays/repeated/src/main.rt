// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that repeat one value. Neither their MIR nor their proofs grow with the length.

#![total]

#[derive(Clone, Copy)]
struct Slot {
    key: Option<u32>,
    next: &'static u8,
}

#[derive(Clone, Copy)]
struct Marked {
    marks: [u8; 2],
    count: u8,
    ghost is_small: { count < 3 },
}

const PAIR: [u8; 2] = [2; 2];
const SUMS: [u8; 2] = [1 + 1, 2];

const fn filled(value: u8) -> [u8; 50_000] {
    [value; 50_000]
}

static ONE: u8 = 1;
static ZEROS: [u8; 1_000_000] = [0; 1_000_000];
static GRID: [[u8; 300]; 200] = [[7; 300]; 200];
static SLOTS: [Slot; 20_000] = [Slot { key: None, next: &ONE }; 20_000];
static EMPTY: [Option<u16>; 30_000] = [None; 30_000];
static ROWS: [[u8; 2]; 2] = [[1; 2], [2; 2]];
static SHORT: &[u8] = &[2; 3];
static MARKED: [Marked; 20_000] = [Marked { marks: [2; 2], count: 2 }; 20_000];
static LETTERS: ([char; 3], char) = (['a'; 3], 'b');

/// The compiler runs this call.
static COMPUTED: [u8; 50_000] = filled(34);

fn length() -> usize
    ensures { result ≡ 1000000 }
{
    let bytes: &[u8] = &ZEROS;
    bytes.len()
}

fn seven() -> u8
    ensures { result ≡ 7 }
{
    GRID[199][299]
}

/// Short ones compute.
fn eight() -> u8
    ensures { result ≡ 8 }
{
    ROWS[1][1] + PAIR[1] + SUMS[0] + SHORT[2]
}

fn main() -> u8 {
    if EMPTY[29_999].is_some() || SLOTS[19_999].key.is_some() || LETTERS.0[2] != 'a' {
        return 1;
    }
    if eight() != 8 || MARKED[19_999].count != 2 {
        return 1;
    }
    ZEROS[length() - 1] | seven().wrapping_add(*SLOTS[19_999].next).wrapping_add(COMPUTED[49_999])
}
