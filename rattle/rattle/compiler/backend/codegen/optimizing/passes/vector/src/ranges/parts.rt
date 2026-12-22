// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stores that together fill the items of a range, as the fields of a struct do.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.vector.specs.Parts use HasPart, HasParts, ItemSized, part_of, with_part };
ghost { from Rattle.vector.types use ranges-parts-Part as Part };
ghost { from RattleLemmas.Widths use bytes };

use crate::groups::Group;
use machine::Width;
use mid::Addr;
use support::word;

/// A store that leaves gaps.
#[derive(Clone, Copy)]
pub struct Part {
    pub row: usize,
    pub lanes: Group,
}

/// The stores of an item of `all` lanes, which wait until each has come. The part in place `i` lies
/// `i` lanes into the item, whose first place has the displacement `low`. `row` is the first of
/// them to come.
#[derive(Clone, Copy)]
pub struct Waiting {
    pub row: usize,
    pub w: Width,
    pub all: usize,
    pub low: i32,
    pub parts: [Option<Part>; 4],
}

/// How many lanes into its item the address lies, or else 4.
pub fn place_of(addr: Addr, x: Waiting) -> usize
    ensures { (result < 4) → (addr.disp ≡ x.low +ℤ pos (result * bytes (width x.w))) }
{
    let bytes = word::bytes(x.w) as i64;
    for i in 0..4 {
        if addr.disp as i64 == x.low as i64 + i as i64 * bytes {
            return i;
        }
    }
    4
}

/// Whether the item's parts may be joined: two or four in one word, or three by look-ups.
pub fn is_item(x: Waiting) -> bool
    ensures { result ≡ true → ItemSized x }
{
    (x.all == 2 || x.all == 3 || x.all == 4) && x.all as u32 * word::bytes(x.w) <= 8
}

/// Whether the place has no part yet.
pub fn is_free(x: Waiting, place: usize) -> bool
    requires { (place < 4) }
    ensures { result ≡ true → part_of x place ≡ Option.none }
{
    if x.parts[place].is_none() {
        return true;
    }
    false
}

pub fn with_part(x: Waiting, place: usize, row: usize, lanes: Group) -> Waiting
    requires { (place < 4) × (length x.parts ≡ 4) }
    ensures { (result ≡ with_part x place row lanes) × (length result.parts ≡ 4) }
{
    let mut now = x;
    now.parts[place] = Some(Part { row, lanes });
    now
}

/// Whether each of the item's parts has come.
pub fn is_whole(x: Waiting) -> bool
    ensures { result ≡ true → HasParts x }
{
    if x.all > 4 {
        return false;
    }
    for i in 0..x.all {
        if let None = x.parts[i] {
            return false;
        }
    }
    true
}

/// The lanes of place `i`, whose part has come.
pub fn lanes_at(x: Waiting, i: usize) -> Group
    requires { (i < 4) × HasPart x i }
    ensures { (p : Part) → part_of x i ≡ Option.some p → result ≡ p.lanes }
{
    x.parts[i].unwrap().lanes
}
