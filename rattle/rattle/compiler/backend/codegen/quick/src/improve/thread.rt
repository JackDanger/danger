// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sends a run past the tests whose answers it already knows.
//!
//! A way starts where a variable is set to something known. It repeats what the old code does
//! from there, without the tests that this decides, and jumps to where the old code goes on.
//! Branches that only pick the value of a variable become conditional moves in the same manner.

ghost { from Rattle.flat.specs.Deciding use Betters, IsReady };
ghost { from Rattle.flat.specs.Threading use CanVerify, IsVerified };
ghost { from RattleLemmas.Tests use IsTrue };

mod cells;
mod check;
mod lives;
mod picks;
mod plan;
mod walk;

use crate::builder::Builder;
use crate::dispatch::insert;
use crate::improve::dead_ends::DeadEnds;
use crate::improve::prune::{Pruner, drop_marked};
use crate::table::Table;
use flat_ir::*;
use plan::Search;
use walk::Walk;

#[derive(Drop)]
pub struct Threader {
    dead_ends: DeadEnds,
    pruner: Pruner,
    search: Search,
    walk: Walk,
    ops: Table<Op>,
    written: u32,
}

impl Threader {
    pub fn new() -> Threader {
        Threader {
            dead_ends: DeadEnds::new(),
            pruner: Pruner::new(),
            search: Search::new(),
            walk: Walk::new(),
            ops: Table::new(),
            written: 0,
        }
    }

    pub fn run<level l>(&mut self, b: &mut Builder)
    where
        l >= 1,
        logic l
        requires { IsReady b.old }
        ensures { Betters b.old b.new }
    {
        self.written = 0;
        if b.targets.len() == 0 {
            return;
        }
        let survey = self.search.survey(b, &mut self.dead_ends);
        self.dead_ends.drop_branches(b);
        if survey.has_start(b) {
            self.thread(b);
        }
    }

    /// How many ways around tests the last run wrote.
    pub fn ways_written(&self) -> u32 {
        self.written
    }

    fn thread<level l>(&mut self, b: &mut Builder)
    where
        l >= 1,
        logic l
        requires { IsReady b.old × (length self.old.search.are_tested ≡ length b.old.variables) }
        ensures { Betters b.old b.new }
    {
        if !self.find(b) {
            return;
        }
        self.written = self.search.ways;
        drop_marked(b, &self.search.are_dropped);
        insert(b, &self.search.plan, &mut self.ops);
        self.pruner.run(b);
    }

    /// A refused pick doesn't take the ways around tests with it.
    fn find(&mut self, b: &Builder) -> bool
        requires { IsReady b.now × (length self.old.search.are_tested ≡ length b.now.variables) }
        ensures {
            IsTrue result → CanVerify b.now self.new.search × IsVerified b.now self.new.search
        }
    {
        self.find_with(b, true) || self.search.picked_to > 0 && self.find_with(b, false)
    }

    fn find_with(&mut self, b: &Builder, may_pick: bool) -> bool
        requires { IsReady b.now × (length self.old.search.are_tested ≡ length b.now.variables) }
        ensures found {
            IsTrue result → CanVerify b.now self.new.search × IsVerified b.now self.new.search
        }
        ensures again { length self.new.search.are_tested ≡ length b.now.variables }
    {
        self.search.make(b, &mut self.walk, may_pick)
            && check::may_thread(b, &self.search, &mut self.walk)
    }
}
