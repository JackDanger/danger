// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walking a table's used slots, in order. It reads 64 bytes at a time, since each step is a branch that is hard
//! to predict.

use super::HashTable;
use super::window::{first_lane, other_lanes, used_of_16, used_of_32};
use core::marker::Model;

#[derive(Clone, Copy)]
pub(crate) struct Cursor {
    start: usize,
    /// Which of the 64 slots from `start` are used and still to come.
    used: u64,

    ghost is_aligned: { start % 64 ≡ 0 },
}

impl Model for Cursor {
    ghost Value = { specs.table.Cursor };
    ghost Cursor = { λ start used. record { start = start; used = used } };
}

impl Cursor {
    #[inline]
    pub(crate) fn new(table: &HashTable) -> Cursor
        requires { table.now.len ≡ 0 → specs.table.IsBlank table.now }
        ensures { (slot : ℕ) → specs.table.is_ahead table.now result slot ≡ specs.table.is_used table.now slot }
    {
        if table.len() == 0 {
            return Cursor {
                start: table.block.mask() / 64 * 64,
                used: 0,
            };
        }
        Cursor {
            start: 0,
            used: first_used(table),
        }
    }

    #[inline(always)]
    pub(crate) fn next(&mut self, table: &HashTable) -> Option<usize>
        ensures steps { (slot : ℕ) → result ≡ Some slot → specs.table.Steps table.now self.old slot self.new }
        ensures ends {
            result ≡ None → (i : ℕ)
            → (specs.table.is_ahead table.now self.old i ≡ false) × (specs.table.is_ahead table.now self.new i ≡ false)
        }
    {
        self.next_of(table, !0)
    }

    /// `next`, where at most `left` are to come. After the last, it doesn't read the rest of the table.
    #[inline(always)]
    pub(crate) fn next_of(&mut self, table: &HashTable, left: usize) -> Option<usize>
        requires { left ≡ 0 → (i : ℕ) → specs.table.is_ahead table.now self.old i ≡ false }
        ensures steps { (slot : ℕ) → result ≡ Some slot → specs.table.Steps table.now self.old slot self.new }
        ensures ends {
            result ≡ None → (i : ℕ)
            → (specs.table.is_ahead table.now self.old i ≡ false) × (specs.table.is_ahead table.now self.new i ≡ false)
        }
    {
        // Only the proof reads this.
        let mut _start = self.start;
        while self.used == 0 {
            if self.start + 63 >= table.block.mask() || left == 0 {
                return None;
            }
            self.start += 64;
            _start = self.start;
            self.used = used_from(table, self.start);
        }
        let slot = self.start + first_lane(self.used);
        self.used = other_lanes(self.used);
        Some(slot)
    }
}

#[inline(always)]
fn first_used(table: &HashTable) -> u64
    requires { 0 < table.now.len }
    ensures { specs.window.AreLanes 64 (specs.table.is_used table.now) result }
{
    if table.block.mask() == 0 {
        used_of_16(table.block.bytes())
    } else {
        first_used_of_large(table)
    }
}

#[inline(never)]
fn first_used_of_large(table: &HashTable) -> u64
    requires { 0 < table.now.mask }
    ensures { specs.window.AreLanes 64 (specs.table.is_used table.now) result }
{
    if table.block.mask() < 32 {
        used_of_32(table.block.bytes(), 0)
    } else {
        used_from(table, 0)
    }
}

fn used_from(table: &HashTable, start: usize) -> u64
    requires { start + 63 ≤ table.now.mask }
    ensures { specs.window.AreLanes 64 (λ lane. specs.table.is_used table.now (start + lane)) result }
{
    let bytes = table.block.bytes();
    let low = used_of_32(bytes, start);
    let high = used_of_32(bytes, start + 32);
    low | high << 32
}
