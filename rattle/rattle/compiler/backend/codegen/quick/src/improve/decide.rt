// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Replaces code that depends only on how two values compare.
//!
//! A span starts at a branch, and has only tests of the same pair and arithmetic on constants. It
//! is run once for each order of the pair. What the runs leave is then computed from the flags,
//! and what they go on to is chosen by as few branches as will do.

ghost { from Rattle.flat.specs.Deciding use Advances, Betters, Covers, HasPut, IsReady, MayPut };

mod check;
mod orders;
mod plan;
mod trace;
mod uses;

use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;
use orders::*;
use plan::Planner;
pub use plan::constant;
pub use trace::bits_of;
use uses::Uses;
pub use uses::third;

#[derive(Drop)]
pub struct Decider {
    uses: Uses,
    planner: Planner,
    cells: Table<Cell>,
    /// How many words the spans that the last run wrote put together.
    packed: u32,
    new_cells: Table<Cell>,
}

impl Decider {
    pub fn new() -> Decider {
        Decider {
            uses: Uses::new(),
            planner: Planner::new(),
            cells: Table::new(),
            new_cells: Table::new(),
            packed: 0,
        }
    }

    /// With `may_wait`, it leaves the spans that threading may do better with.
    pub fn run<level l>(&mut self, b: &mut Builder, may_wait: bool)
    where
        l >= 1,
        logic l
        requires { IsReady b.old }
        ensures { Betters b.old b.new }
    {
        self.planner.may_wait = may_wait;
        self.planner.has_waited = false;
        self.packed = 0;
        let mut position = plan::next_start(b, 1);
        if position >= b.position() {
            return;
        }
        self.uses.find(b);
        while position < b.position() {
            let len = self.decide(b, position);
            position = plan::next_start(b, position + len.max(1));
        }
    }

    pub fn packed(&self) -> u32 {
        self.packed
    }

    pub fn has_waited(&self) -> bool {
        self.planner.has_waited
    }

    /// Gives the length of the span that it replaced or left for later, or zero.
    fn decide(&mut self, b: &mut Builder, start: u32) -> u32
        requires {
            IsReady b.old × Covers self.old.uses b.old × (0 < start) × (start < length b.old.ops)
        }
        ensures advances { Advances b.old b.new }
        ensures covers { Covers self.new.uses b.new }
        ensures inside { (start < length b.new.ops) × (start + result ≤ length b.new.ops) }
    {
        let pair = match self.planner.plan(b, &self.uses, start, &mut self.cells) {
            Ok(pair) => pair,
            Err(waiting) => return waiting.len,
        };
        let (fresh, cells) = (&self.planner.fresh, &mut self.cells);
        if !check::may_replace(
            b,
            fresh,
            start,
            pair,
            &self.uses,
            cells,
            &mut self.new_cells,
        ) {
            return 0;
        }
        self.replace(b, start);
        self.planner.fresh.len()
    }

    fn replace(&mut self, b: &mut Builder, start: u32)
        requires { Covers self.old.uses b.old × MayPut b.old self.old.planner.fresh start }
        ensures puts {
            HasPut b.old b.new self.old.planner.fresh start (length self.old.planner.fresh)
        }
        ensures covers { Covers self.new.uses b.new }
        ensures same { self.new.planner ≡ self.old.planner }
    {
        for index in 0..self.planner.fresh.len() {
            let op = self.planner.fresh.item(index);
            b.ops.put(start + index, op);
            self.uses.note(op, start + index);
            self.packed = self.packed.wrapping_add((op.kind == Kind::Insert) as u32);
        }
    }
}
