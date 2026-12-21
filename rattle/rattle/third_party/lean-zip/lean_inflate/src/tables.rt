// Modified by Anthropic, 2026-12-13

//! The tables of a block's two codes.

use common::{fixed_distances, fixed_lengths};
use crate::table::{Numbers, Table};

static LENGTH_BASES: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
static LENGTH_EXTRAS: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
static DISTANCE_BASES: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
static DISTANCE_EXTRAS: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

#[inline(always)]
pub fn lengths() -> Numbers
    ensures first { result.first ≡ 257 }
    ensures lists { (result.bases.now ≡ specs.length_bases) × (result.extras.now ≡ specs.length_extras) }
{
    Numbers {
        first: 257,
        bases: &LENGTH_BASES,
        extras: &LENGTH_EXTRAS,
    }
}

#[inline(always)]
pub fn distances() -> Numbers
    ensures first { result.first ≡ 0 }
    ensures lists { (result.bases.now ≡ specs.distance_bases) × (result.extras.now ≡ specs.distance_extras) }
{
    Numbers {
        first: 0,
        bases: &DISTANCE_BASES,
        extras: &DISTANCE_EXTRAS,
    }
}

#[derive(Drop)]
pub struct Tables {
    pub main: Table,
    pub back: Table,
}

impl Tables {
    pub fn new() -> Box<Tables> {
        Box::new(Tables {
            main: Table::new(),
            back: Table::new(),
        })
    }

    /// False if the format doesn't allow the codes.
    pub fn set(&mut self, lengths: &[u8], back_lengths: &[u8]) -> bool
        requires few { 256 < length lengths.now × length lengths.now ≤ 288 × length back_lengths.now ≤ 288 }
        requires short { specs.AllLe 15 lengths.now × specs.AllLe 15 back_lengths.now }
        ensures allowed { result ≡ (specs.literals_do lengths.now && specs.distances_do back_lengths.now) }
        ensures ready { result ≡ true → specs.ReadyFor self.new lengths.now back_lengths.now }
    {
        let (code, back) = (&mut self.main.code, &mut self.back.code);
        code.set(lengths);
        back.set(back_lengths);
        if !(code.is_whole() || code.is_lone()) || lengths[256] == 0 {
            return false;
        }
        if !(back.is_whole() || back.is_lone() || back.is_codeless()) {
            return false;
        }
        self.back.fill(distances());
        self.main.fill(self::lengths());
        true
    }

    pub fn fixed() -> Box<Tables>
        ensures { specs.IsFixed result }
    {
        let mut tables = Tables::new();
        tables.set(fixed_lengths(), fixed_distances());
        tables
    }
}
