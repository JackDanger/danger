// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Works out where a recipe's parts will lie.

ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
ghost {
  from Rattle.recipes.specs.Fitting use
    AreListed, IfPlain, IsFrameAfter, IsListed, units_in, width_of
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.Option use some };

use crate::data::{Datum, Operand};
use crate::few::fill;
use base::ItemId;
use limits::MAX_OFFSET;

#[derive(Drop)]
pub struct Frame {
    /// The position of the first piece.
    pub base: u64,
    /// Each type with no parameters, and which word has the distance to it.
    pub plain: Vec<(ItemId, u64)>,
    /// The zeros that lead to the first of those words.
    pub padding: Vec<Datum>,
    pub body_units: u64,
    pub distances: usize,
}

impl Frame {
    pub fn new() -> Frame {
        Frame {
            base: 0,
            plain: Vec::new(),
            padding: Vec::new(),
            body_units: 0,
            distances: 0,
        }
    }

    /// Replaces it by the frame of this recipe.
    pub fn fit(&mut self, head: &[Datum], body: &[Datum])
        requires { length head.now ≤ MAX_OFFSET × length body.now ≤ MAX_OFFSET }
        ensures frame { IsFrameAfter (units_in head.now) self.new }
        ensures listed {
            AreListed self.new.plain head.now × AreListed self.new.plain body.now
        }
    {
        let start = unit_count(head);
        self.base = start;
        self.plain.clear();
        self.padding.clear();
        self.distances = 0;
        self.add_all(head, start);
        self.body_units = self.add_all(body, start);
    }

    /// Gives how many units they take.
    fn add_all(&mut self, items: &[Datum], start: u64) -> u64
        requires frame { IsFrameAfter start self.old }
        requires sizes { start < 2 ^ 34 × length self.old.plain + length items.now < 2 ^ 33 }
        ensures frame { IsFrameAfter start self.new }
        ensures size {
            length self.new.plain ≤ length self.old.plain + length items.now
        }
        ensures kept {
            (id : ℕ) → IsListed self.old.plain id → IsListed self.new.plain id
        }
        ensures listed { AreListed self.new.plain items.now }
    {
        let mut count: u64 = 0;
        for item in items {
            count = count.wrapping_add(width(*item));
            self.note(*item, start);
        }
        count
    }

    #[inline(always)]
    fn note(&mut self, item: Datum, start: u64)
        requires frame { IsFrameAfter start self.old }
        requires sizes { start < 2 ^ 34 × length self.old.plain < 2 ^ 33 }
        ensures frame { IsFrameAfter start self.new }
        ensures size { length self.new.plain ≤ length self.old.plain + 1 }
        ensures kept {
            (id : ℕ) → IsListed self.old.plain id → IsListed self.new.plain id
        }
        ensures listed { IfPlain (IsListed self.new.plain) item }
    {
        match item {
            Datum::Operand(Operand::Plain(id)) => self.add(id, start),
            Datum::Distance(_) => self.distances = self.distances.saturating_add(1),
            _ => {}
        }
    }

    fn add(&mut self, id: ItemId, start: u64)
        requires frame { IsFrameAfter start self.old }
        requires sizes { start < 2 ^ 34 × length self.old.plain < 2 ^ 33 }
        ensures frame { IsFrameAfter start self.new }
        ensures size { length self.new.plain ≤ length self.old.plain + 1 }
        ensures kept {
            (id : ℕ) → IsListed self.old.plain id → IsListed self.new.plain id
        }
        ensures listed { IsListed self.new.plain id }
    {
        if let Some(_index) = find(self.plain.as_slice(), id) {
            return;
        }

        self.align(start);
        self.plain.push((id, self.base / 4));
        self.distances = self.distances.saturating_add(1);
        self.base += 4;
    }

    fn align(&mut self, start: u64)
        requires { IsFrameAfter start self.old × start < 2 ^ 34 }
        ensures frame { IsFrameAfter start self.new × (self.new.plain ≡ self.old.plain) }
        ensures aligned { (start + units_in self.new.padding) % 4 ≡ 0 }
    {
        if self.plain.len() == 0 {
            let gap = (4 - start % 4) % 4;
            fill(&mut self.padding, Datum::Number(0), gap as usize);
            self.base = start + gap;
        }
    }

    pub fn byte_count(&self) -> usize {
        self.base.saturating_add(self.body_units).saturating_mul(2) as usize
    }
}

/// Gives its position among them.
pub fn find(plain: &[(ItemId, u64)], id: ItemId) -> Option<usize>
    ensures found {
        IfSome result λ index.
          index < length plain.now × (word : ℕ) × (get_elem__ plain.now index ≡ some (id, word))
    }
    ensures missing { result ≡ None → ¬ IsListed plain.now id }
{
    for index in 0..plain.len() {
        if plain[index].0.to_bits() == id.to_bits() {
            return Some(index);
        }
    }
    None
}

pub fn unit_count(items: &[Datum]) -> u64
    ensures { units_in items.now < 2 ^ 64 → result ≡ units_in items.now }
{
    let mut count: u64 = 0;
    for item in items {
        count = count.wrapping_add(width(*item));
    }
    count
}

#[inline(always)]
fn width(datum: Datum) -> u64
    ensures { result ≡ width_of datum }
{
    match datum {
        Datum::Mark(_) => 0,
        Datum::Number(_) | Datum::Operand(_) | Datum::Position(_) => 1,
        Datum::Distance(_) | Datum::Word(_) | Datum::Back(_) => 4,
    }
}
