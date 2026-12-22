// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small uses of the library whose proofs cite its clauses and lemmas.

use std::collections::{BinaryHeap, HashMap};
use std::num::ParseIntError;

ghost { from Rattle.core.specs.Text.Utf8 use IsUtf8 };
ghost { from Rattle.core.specs.Traits.Cmp use text_eq };
ghost { from Rattle.std.specs.Collections.Hashed use is_some, lookup };
ghost { from native.Bool use eqb };
ghost { from native.List use get_elem? };
ghost { from std.Bool use cond };
ghost { from std.List use reverse };

pub fn shortest_wait(waits: &mut [u16]) -> u16
    requires { 0 < length waits.old }
    ensures least { (i wait : ℕ) → get_elem? waits.old i ≡ Some wait → result ≤ wait }
    ensures listed { (i : ℕ) × (get_elem? waits.old i ≡ Some result) }
{
    waits.sort();
    waits[0]
}

pub fn ranked_bids(opening: u32, counter: u32, closing: u32) -> Vec<u32>
    ensures { length result ≡ 3 }
{
    let mut bids = BinaryHeap::new();
    bids.push(opening);
    bids.push(counter);
    bids.push(closing);
    bids.into_sorted_vec()
}

pub fn repaint(row: &mut [u8], color: u8, column: usize) -> u8
    requires { column < length row.old }
    ensures { result ≡ color }
{
    row.fill(color);
    row[column]
}

pub fn pair_fare(seats: usize, fare: u16, aisle: usize, window: usize) -> Option<u32>
    ensures { elim result [ Some it ↦ it ≡ 2 * fare | None ↦ seats ≤ max aisle window ] }
{
    let fares = vec![fare; seats];
    if aisle < fares.len() && window < fares.len() {
        Some(fares[aisle] as u32 + fares[window] as u32)
    } else {
        None
    }
}

pub fn spare_slots(rack: (usize, usize), bay: usize, used: usize) -> usize
    requires { bay < rack.0 }
    ensures { result ≡ rack.1 - used }
{
    let (bays, slots) = rack;
    let shelves = vec![vec![false; slots]; bays];
    let shelf = &shelves[bay];
    shelf.len().saturating_sub(used)
}

pub fn snapshot_matches(readings: &Vec<u32>) -> bool
    ensures { result ≡ true }
{
    let snapshot = readings.to_vec();
    snapshot == *readings
}

pub fn same_offsets(planned: &[i16], actual: &[i16]) -> bool
    requires { planned.now ≡ actual.now }
    ensures { result ≡ true }
{
    planned == actual
}

pub fn delivered_copy(title: &str) -> Option<String>
    ensures { result ≡ Some title.now }
{
    let ordered = String::from(title);
    let delivered = String::from(title);
    if ordered == delivered {
        Some(delivered)
    } else {
        None
    }
}

pub fn next_revision(saved: &Vec<u16>, draft: &Vec<u16>, revision: u32) -> u64
    ensures { result ≡ revision → saved.now ≡ draft.now }
{
    let current = revision as u64;
    if saved == draft { current } else { current + 1 }
}

pub fn confirmed<'a>(typed: &'a String, retyped: &String) -> Option<&'a String>
    ensures { elim result [ Some it ↦ it.now ≡ retyped.now | None ↦ ⊤ ] }
{
    if typed == retyped { Some(typed) } else { None }
}

pub fn padding(field: &str) -> usize
    ensures { result ≤ length field.now }
{
    field.len() - field.trim().len()
}

pub fn accepted_note(raw: Vec<u8>, limit: usize) -> Option<Vec<u8>>
    ensures { elim result [ Some it ↦ IsUtf8 it × length it ≤ limit | None ↦ ⊤ ] }
{
    if raw.len() <= limit && raw.is_ascii() {
        Some(raw)
    } else {
        None
    }
}

#[never_panics]
pub fn greek_letter(place: u32) -> char
    requires { place < 17 }
    ensures { result ≡ 945 + place }
{
    char::from_u32(945 + place).unwrap()
}

pub fn default_port() -> Result<u16, ParseIntError>
    ensures { result ≡ Ok 8443 }
{
    "8443".parse::<u16>()
}

pub fn reread_ticket(ticket: u32) -> Result<u64, ParseIntError>
    ensures { result ≡ Ok ticket }
{
    let written = ticket.to_string();
    written.parse::<u64>()
}

pub fn relayed_turn(left: i32, right: i32, goes_left: bool) -> Result<i32, ParseIntError>
    ensures { result ≡ Ok (cond goes_left left right) }
{
    let degrees = if goes_left { left } else { right };
    let message = degrees.to_string();
    message.parse::<i32>()
}

pub fn file_mode() -> Result<u16, ParseIntError>
    ensures { result ≡ Ok 416 }
{
    u16::from_str_radix("640", 8)
}

pub fn packet_len(header: Vec<u8>, body: Vec<u8>, trailer: Vec<u8>) -> usize
    ensures { result ≡ length header + length body + length trailer }
{
    let parts = vec![header, body, trailer];
    parts.concat().len()
}

pub fn half_price(prices: &mut HashMap<u32, u16>, item: u32, listed: u16) -> Option<u16>
    requires { lookup prices.old (eqb item) ≡ None }
    ensures { result ≡ Some (listed / 2) }
{
    *prices.entry(item).or_insert(listed) /= 2;
    prices.get(&item).copied()
}

pub fn tally_of(tallies: &mut HashMap<u8, u64>, kind: u8) -> u64
    ensures { result ≡ elim (lookup tallies.old (eqb kind)) [ Some had ↦ had | None ↦ 0 ] }
{
    *tallies.entry(kind).or_default()
}

pub fn seat_couple(
    tables: &mut HashMap<u16, u8>,
    host: u16,
    partner: u16,
    table: u8,
) -> (bool, bool)
    ensures host { result.0 ≡ true }
    ensures partner { result.1 ≡ true }
{
    tables.insert(host, table);
    tables.insert(partner, table);
    (tables.contains_key(&host), tables.contains_key(&partner))
}

pub fn is_stocked(stock: &HashMap<String, u32>, item: &str) -> bool
    ensures { result ≡ is_some (lookup stock.now (text_eq item.now)) }
{
    stock.contains_key(item)
}

pub fn ring_mask(bits: u32) -> Option<u64>
    ensures { elim result [ Some it ↦ it + 1 ≡ 2 ^ bits | None ↦ 40 ≤ bits ] }
{
    if bits >= 40 {
        return None;
    }
    let capacity: u64 = 1 << bits;
    Some(capacity - 1)
}

pub fn light_year_digits() -> usize
    ensures { result ≡ 16 }
{
    let meters: u64 = 9_460_730_472_580_800;
    meters.to_string().len()
}

pub fn gauge_cell(level: u8) -> (String, usize)
    ensures { length result.0 + result.1 ≡ 3 }
{
    let shown = level.to_string();
    let column: usize = 3;
    let gap = column.saturating_sub(shown.len());
    (shown, gap)
}

pub fn mirrored(corners: [u8; 3]) -> [u8; 3]
    ensures { result ≡ reverse corners }
{
    [corners[2], corners[1], corners[0]]
}
