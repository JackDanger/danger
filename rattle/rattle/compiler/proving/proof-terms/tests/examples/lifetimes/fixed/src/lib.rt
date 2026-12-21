// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls that pick a lifetime which one of the caller's bounds fixes.

#[derive(Clone, Copy, Drop)]
pub struct Entry<'a>(&'a u8);

pub trait Lookup<'a> {
    fn get(&mut self) -> Entry<'a>;

    fn has(&self, entry: Entry<'_>) -> bool;
}

fn read<'a, L: Lookup<'a>>(_table: &mut L, entry: &Entry<'_>) -> u8 {
    *entry.0
}

pub fn get_and_read<'a, L: Lookup<'a>>(table: &mut L) -> u8 {
    let entry = table.get();
    read(table, &entry)
}

pub fn has_own_entry<'a, L: Lookup<'a>>(table: &mut L) -> bool {
    let entry = table.get();
    table.has(entry)
}

fn count<'a, L: Lookup<'a>>(tables: &[L]) -> usize {
    tables.len()
}

pub fn count_all<'a, L: Lookup<'a>>(tables: &'a [L]) -> usize {
    count(tables)
}
