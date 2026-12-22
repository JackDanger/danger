// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers some locals or terms from zero, in the order in which they come up.

ghost { from Rattle.mir.specs.Meaning use option_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from std.Option use none, some };

use crate::table::Table;

/// A number counts only if its item points back to it, so clearing takes constant time.
#[derive(Drop)]
pub struct Numbering {
    items: Table<u32>,
    numbers: Table<u32>,
    ghost in_range: { All (λ item. item < length numbers) items },
}

impl Numbering {
    ghost { from Rattle.mir_optimizer.specs.Numbering use AddsOnly, Extends, number_of };

    pub fn new() -> Self
        ensures { result.items ≡ [] }
    {
        Numbering {
            items: Table::new(),
            numbers: Table::new(),
        }
    }

    pub fn clear(&mut self)
        ensures { self.new.items ≡ [] }
    {
        self.items.truncate(0);
    }

    pub fn items(&self) -> &Table<u32>
        ensures { result.now ≡ self.now.items }
    {
        &self.items
    }

    /// A new item may lie past `numbers`, and a number from before `clear` past `items`.
    #[inline]
    pub fn find(&self, item: u32) -> Option<u32>
        ensures number { option_of result ≡ number_of self.now item }
        ensures listed { IfSome result λ it. it < length self.now.items }
    {
        let number = self.numbers.try_get(item)?;
        let own = self.items.try_get(number)?;
        if own == item { Some(number) } else { None }
    }

    #[inline]
    pub fn number(&mut self, item: u32) -> u32
        ensures number { number_of self.new item ≡ some result }
        ensures others { Extends self.old self.new }
        ensures grows { length self.old.items ≤ length self.new.items }
        ensures listed { result < length self.new.items }
        ensures only { AddsOnly item self.old self.new }
    {
        match self.find(item) {
            Some(number) => number,
            None => self.add(item),
        }
    }

    pub fn add(&mut self, item: u32) -> u32
        requires { number_of self.old item ≡ none }
        ensures next { (result ≡ length self.old.items) × (length self.new.items ≡ result + 1) }
        ensures items { self.new.items ≡ self.old.items ++ [ item ] }
        ensures number { number_of self.new item ≡ some result }
        ensures others { Extends self.old self.new }
        ensures only { AddsOnly item self.old self.new }
        ensures rest {
            (other : ℕ)
            → (other ≡ item → ⊥)
            → number_of self.old other ≡ none
            → number_of self.new other ≡ none
        }
    {
        self.numbers.reach(item);
        let number = self.items.push(item);
        self.numbers.put(item, number);
        number
    }
}
