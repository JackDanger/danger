// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How many statements of others' code a crate may look at and take up.

use super::Budget;
use base::ItemId;
use std::collections::HashMap;

/// The search stops once it has found this many times as much as the crate can take up.
const LOOKAHEAD: u64 = 4;

#[derive(Drop)]
pub struct Allowance {
    /// How many the crate may take up.
    pub fuel: u64,
    /// How many more the search may find.
    room: u64,
    /// How many more may bring their own fuel.
    free: u64,
    free_copies: u32,
    /// How many instances each function has below each entry.
    copies: HashMap<u128, u32>,
}

impl Allowance {
    pub fn new(budget: Budget, own_size: u64) -> Self {
        let share = own_size.saturating_mul(budget.specializing_percent as u64) / 100;
        let fuel = share.saturating_add(budget.specializing_fuel as u64);
        Allowance {
            fuel,
            room: fuel.saturating_mul(LOOKAHEAD),
            free: budget.free_statements as u64,
            free_copies: budget.free_copies,
            copies: HashMap::new(),
        }
    }

    /// Whether the search may add this function. An instance has an entry: the first instance on the
    /// chain of calls to it, which code that isn't generic calls.
    pub fn admits(&mut self, function: ItemId, size: u64, entry: Option<u32>) -> bool {
        if let Some(entry) = entry
            && self.is_free(function, size, entry)
        {
            self.fuel = self.fuel.saturating_add(size);
            return true;
        }
        let Some(room) = self.room.checked_sub(size) else {
            return false;
        };
        self.room = room;
        true
    }

    /// Whether the function has used up its free instances below the entry.
    pub fn multiplies(&self, function: ItemId, entry: u32) -> bool {
        self.count(key_of(function, entry)) >= self.free_copies
    }

    fn count(&self, key: u128) -> u32 {
        self.copies.get(&key).copied().unwrap_or(0)
    }

    /// Each entry brings a few instances of every function below it, so that fuel limits only those
    /// that multiply.
    fn is_free(&mut self, function: ItemId, size: u64, entry: u32) -> bool {
        let key = key_of(function, entry);
        let count = self.count(key);
        if count >= self.free_copies || self.free < size {
            return false;
        }
        self.copies.insert(key, count + 1);
        self.free -= size;
        true
    }
}

fn key_of(function: ItemId, entry: u32) -> u128 {
    (entry as u128) << 64 | function.to_bits() as u128
}
