// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that a call sends, and those that a function receives.

use crate::builder::Word;
use crate::call::convention::{Locations, Slots};
use ids::{At, Class};
use mid::Reg;

/// A call's words, and where each travels.
#[derive(Drop)]
pub struct Arguments {
    pub(crate) slots: Slots,
    pub(crate) locations: Locations,
    pub(crate) words: Vec<Word>,

    ghost paired: { length locations ≡ length words },
    ghost counted: { slots.stack ≤ length locations },
}

impl Arguments {
    ghost { from Rattle.to_mid.specs.Internal.Calls use Adds, IsListed, passing_for };
    ghost { from Rattle.to_mid.specs.Internal.Existing use AddsWord };

    pub(crate) fn new() -> Arguments
        ensures lists { IsListed result.slots result.locations [] }
        ensures words { result.words ≡ [] }
    {
        Arguments {
            slots: Slots::new(),
            locations: Locations::new(),
            words: Vec::new(),
        }
    }

    pub(crate) fn add_at(&mut self, location: At, value: Word)
        ensures slots { self.new.slots ≡ self.old.slots }
        ensures locations { self.new.locations ≡ self.old.locations ++ [ location ] }
        ensures words { self.new.words ≡ self.old.words ++ [ value ] }
        ensures needs { AddsWord self.old.words self.new.words value }
    {
        self.locations.push(location);
        self.words.push(value);
    }

    pub(crate) fn add(&mut self, class: Class, value: Word)
        ensures value { Adds self.old self.new (passing_for class) [ value ] }
        ensures needs { AddsWord self.old.words self.new.words value }
    {
        self.slots.next(class, &mut self.locations);
        self.words.push(value);
    }
}

/// A function's own words, and where each arrives.
#[derive(Drop)]
pub struct Parameters {
    pub(crate) slots: Slots,
    pub(crate) locations: Locations,
    pub(crate) registers: Vec<Reg>,

    ghost counted: { slots.stack ≤ length locations },
}

impl Parameters {
    ghost { from Rattle.to_mid.specs.Internal.Calls use in_so_many, passing_for };
    ghost { from Rattle.to_mid.specs.Internal.Calls.Parameters use Adds };

    pub(crate) fn add_words(&mut self, total: u64, own: Reg, second: Reg)
        ensures { Adds self.old self.new (in_so_many total) (take total [ own, second ]) }
    {
        if total == 0 {
            return;
        }
        self.add(Class::Int, own);
        if total > 1 {
            self.add(Class::Int, second);
        }
    }

    pub(crate) fn add(&mut self, class: Class, register: Reg)
        ensures { Adds self.old self.new (passing_for class) [ register ] }
    {
        self.slots.next(class, &mut self.locations);
        self.registers.push(register);
    }
}
