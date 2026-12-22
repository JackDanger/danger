// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses the words that a loop's second version holds, and the writes that it has to test.

mod bases;
pub mod blocks;
pub mod count;
mod steady;
pub mod tests;
pub mod words;

ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.TheConstants use
    motion-versions-search-blocks-MAX_BLOCKS as MAX_BLOCKS,
    motion-versions-search-tests-MAX_TESTS as MAX_TESTS
};
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.Checks.Versions use Chosen as Chosen_, Few, Listed };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::unroll::peel::Loop;
use blocks::{Blocks, MAX_BLOCKS, has};
use count::Count;
use mid::Func;
use tests::Tests;
use words::{Known, Words};

#[derive(Drop)]
pub struct Version {
    pub blocks: Blocks,
    pub words: Words,
    pub tests: Tests,
    /// What the loop tests before it takes the copy.
    pub count: Count,
    /// The words that may be read as control enters each block.
    pub readable: [u32; MAX_BLOCKS],
    /// Those that the turn has stored and nothing has written since, and the same at its end.
    pub held: [u32; MAX_BLOCKS],
    pub renewed: u32,
    /// The words stay in the registers that the first turn loads, and that turn makes the tests too.
    pub in_place: bool,
    /// The blocks whose way round has not read each word, so that it makes another first turn.
    pub short: u32,
}

/// A turn that loads this many saves what the tests cost within a few turns.
const MANY_WORDS: usize = 3;

/// Fills the table, and returns what is known on every way to where the copy starts.
fn fill(
    f: &Func,
    over: u32,
    blocks: &Blocks,
    words: &Words,
    what: Known,
    known: &mut [u32; MAX_BLOCKS],
) -> u32
    requires {
        Good f.now × Listed f.now blocks.now × Few words.now × (blocks.now.start < blocks.now.len)
    }
{
    *known = [u32::MAX; MAX_BLOCKS];
    known[0] = 0;
    let mut round = u32::MAX;
    for k in 0..blocks.len {
        if !has(over, k) {
            continue;
        }
        let after = words.known_after(f, blocks.rows(f, k), what, known[k]);
        if has(blocks.next[k], blocks.start) {
            round &= after;
        }
        for to in 1..blocks.len {
            if has(blocks.next[k], to) {
                known[to] &= after;
            }
        }
    }
    round
}

/// The fewest words for which a loop that calls gets a version.
const PAST_CALLS: usize = 2;

/// The most tests of writes that move, in a version that holds bases.
const MAX_MOVING: u32 = 2;

/// A copy that drops lines pays for its tests in so many times fewer turns than one that widens.
const SOONER: u64 = 4;

impl Version {
    pub fn new() -> Version {
        Version {
            blocks: Blocks::new(),
            words: Words::new(),
            tests: Tests::new(),
            count: count::UNKNOWN,
            readable: [0; MAX_BLOCKS],
            held: [0; MAX_BLOCKS],
            renewed: 0,
            in_place: false,
            short: 0,
        }
    }

    /// The blocks of a first turn. One that holds words in place leaves the way aside to the tails.
    pub fn firsts(&self) -> u32
        requires {
            (self.now.blocks.len ≤ MAX_BLOCKS) × (self.now.blocks.start < self.now.blocks.len)
        }
    {
        if self.in_place {
            self.blocks.copied
        } else {
            self.blocks.firsts()
        }
    }

    /// With no word to hold, the copy gains by what only the way aside changes.
    fn pays(&self, f: &Func) -> bool
        requires {
            Good f.now
            × Listed f.now self.now.blocks
            × Few self.now.words
            × (self.now.tests.len ≤ MAX_TESTS)
        }
    {
        if self.words.len == 0 {
            return !self.blocks.are_copied() && self.blocks.fill_memory(f);
        }
        let cost = self.tests.cost();
        (cost > 0 || self.tests.has_table()) && 2 * self.words.gain() as u64 >= cost as u64
    }

    /// Keeps the words that may stay in place, if the address of one rests on another.
    fn find_chains(&mut self, f: &Func) -> bool
        requires { Good f.now × Listed f.now self.old.blocks }
        ensures { (self.new.blocks ≡ self.old.blocks) × Few self.new.words }
    {
        self.words.find(f, &self.blocks, u32::MAX);
        let spoiled = self.words.spoiled(f, &self.blocks);
        let set = !spoiled & !self.words.stored();
        let rooted = self.words.rooted(f, &self.blocks, set);
        self.words.keep(rooted);
        let len = self.words.len;
        if self.words.first_roots(f, &self.blocks) == len {
            return false;
        }
        self.words.group();
        self.words.len == len
    }

    /// Whether each way round loads each word into the same register.
    fn are_owned(&mut self, f: &Func) -> bool
        requires {
            Good f.now
            × Listed f.now self.old.blocks
            × Few self.old.words
            × (self.old.blocks.start < self.old.blocks.len)
        }
        ensures { (self.new.blocks ≡ self.old.blocks) × (self.new.words ≡ self.old.words) }
    {
        let owned = fill(
            f,
            u32::MAX,
            &self.blocks,
            &self.words,
            Known::Owned,
            &mut self.readable,
        );
        owned.trailing_ones() as usize >= self.words.len
    }

    fn find_words(&mut self, f: &Func)
        requires {
            Good f.now
            × Listed f.now self.old.blocks
            × (self.old.blocks.start < self.old.blocks.len)
        }
        ensures {
            Listed f.now self.new.blocks
            × (self.new.blocks.start < self.new.blocks.len)
            × Few self.new.words
        }
    {
        let in_place = self.blocks.are_copied()
            && self.find_chains(f)
            && (self.blocks.is_one_way() || self.are_owned(f));
        self.in_place = in_place;
        self.tests.at_each = in_place;
        if in_place {
            self.blocks.start = 0;
        } else {
            self.words.find(f, &self.blocks, 0);
        }
    }

    /// Keeps the words that lead to others, and that each way round loads.
    fn keep_bases(&mut self, f: &Func)
        requires {
            Good f.now
            × Listed f.now self.old.blocks
            × (self.old.blocks.start < self.old.blocks.len)
        }
        ensures { (self.new.blocks ≡ self.old.blocks) × Few self.new.words }
    {
        self.words.find(f, &self.blocks, u32::MAX);
        let bases = bases::among(f, &self.blocks, &self.words);
        let spoiled = self.words.spoiled(f, &self.blocks);
        let over = self.blocks.copied;
        let read = fill(
            f,
            over,
            &self.blocks,
            &self.words,
            Known::Owned,
            &mut self.readable,
        );
        let set = bases & read & !spoiled & !self.words.stored();
        let rooted = self.words.rooted(f, &self.blocks, set);
        self.words.keep(rooted);
        let len = self.words.len;
        self.words.group();
        if self.words.len < len || !bases::has_counted(f, &self.blocks, &self.words) {
            self.words.keep(0);
        }
    }

    /// Whether the loop is to have a version that holds the bases of its addresses.
    pub fn find_bases(&mut self, turns: &Loop) -> bool
        requires { Turns turns.now }
        ensures { T result → Chosen_ turns.now.f.now self.new }
    {
        let f = turns.f;
        if !self.blocks.list(turns) || !self.blocks.mark_copies(f) {
            return false;
        }
        self.blocks.start = 0;
        self.keep_bases(f);
        if self.words.len == 0 || bases::has_stray(f, &self.blocks, &self.words) {
            return false;
        }
        if !bases::ends_by_count(f, &self.blocks, &self.words) {
            return false;
        }
        (self.in_place, self.count, self.renewed) = (true, count::UNKNOWN, 0);
        self.short = 0;
        self.tests.at_each = true;
        let over = self.blocks.copied;
        fill(
            f,
            over,
            &self.blocks,
            &self.words,
            Known::Owned,
            &mut self.readable,
        );
        // Such tests leave only a loop that the later steps count.
        let is_plain = self.blocks.is_one_way()
            && steady::suits_lanes(f, &self.blocks, &self.words);
        let most = if is_plain { MAX_MOVING } else { 0 };
        if !self.tests.find(f, &self.blocks, &self.words) || self.tests.moving() > most {
            return false;
        }
        let tested = self.tests.blocks(f, &self.blocks);
        self.blocks.mark_tails(f, tested)
    }

    /// Leaves to the tails the arms that come round without some of the words.
    fn drop_short_arms(&mut self, f: &Func)
        requires {
            Good f.now
            × Listed f.now self.old.blocks
            × Few self.old.words
            × (self.old.blocks.start < self.old.blocks.len)
        }
        ensures {
            Listed f.now self.new.blocks × (self.new.blocks.start < self.new.blocks.len)
        }
    {
        let over = self.blocks.copied;
        fill(
            f,
            over,
            &self.blocks,
            &self.words,
            Known::Owned,
            &mut self.readable,
        );
        let mut after = [0u32; MAX_BLOCKS];
        let mut most: u32 = 0;
        for k in 0..self.blocks.len {
            let rows = self.blocks.rows(f, k);
            after[k] = self
                .words
                .known_after(f, rows, Known::Owned, self.readable[k]);
            if has(over, k) && after[k].count_ones() > most.count_ones() {
                most = after[k];
            }
        }
        let mut short = 0;
        for k in 1..self.blocks.len {
            let is_arm = self.blocks.next[k].count_ones() == 1 && !self.blocks.is_on_each_way(k);
            let joins = self.blocks.ways_into(self.blocks.next[k]) > 1;
            short |= ((is_arm && joins && after[k] & most != most) as u32) << k;
        }
        self.blocks.leave_out(short);
    }

    /// Whether the loop only reads, but for a call where a look-up misses, and is to have a version
    /// that holds what the hits load again on each turn.
    pub fn find_past_calls(&mut self, turns: &Loop) -> bool
        requires { Turns turns.now }
        ensures { T result → Chosen_ turns.now.f.now self.new }
    {
        let f = turns.f;
        if !self.blocks.list(turns) || !self.blocks.mark_copies(f) || self.blocks.are_copied() {
            return false;
        }
        self.blocks.start = 0;
        self.words.find(f, &self.blocks, u32::MAX);
        if self.words.len < PAST_CALLS
            || self.blocks.write_memory(f)
            || !self.blocks.call_on_a_miss(f)
        {
            return false;
        }
        self.drop_short_arms(f);
        let over = self.blocks.copied;
        if !has(over, 0) {
            return false;
        }
        self.words.find(f, &self.blocks, u32::MAX);
        let spoiled = self.words.spoiled(f, &self.blocks);
        let read = fill(
            f,
            over,
            &self.blocks,
            &self.words,
            Known::Owned,
            &mut self.readable,
        );
        let rooted = self.words.rooted(f, &self.blocks, read & !spoiled);
        self.words.keep(rooted);
        let len = self.words.len;
        self.words.group();
        if self.words.len < len || len < PAST_CALLS {
            return false;
        }
        (self.in_place, self.count, self.renewed) = (true, count::UNKNOWN, 0);
        self.short = 0;
        self.tests.at_each = true;
        fill(
            f,
            over,
            &self.blocks,
            &self.words,
            Known::Owned,
            &mut self.readable,
        );
        if !self.tests.find(f, &self.blocks, &self.words) {
            return false;
        }
        let tested = self.tests.blocks(f, &self.blocks);
        self.blocks.mark_tails(f, tested)
    }

    fn read_after(&self, f: &Func, k: usize) -> u32
        requires {
            Good f.now
            × Listed f.now self.now.blocks
            × Few self.now.words
            × (k < self.now.blocks.len)
        }
    {
        self.words
            .known_after(f, self.blocks.rows(f, k), Known::Read, self.readable[k])
    }

    /// What the way round that reads the most has read.
    fn most_read(&self, f: &Func) -> u32
        requires { Good f.now × Listed f.now self.now.blocks × Few self.now.words }
    {
        let mut most: u32 = 0;
        for k in 0..self.blocks.len {
            let read = self.read_after(f, k);
            if has(self.blocks.next[k], 0) && read.count_ones() > most.count_ones() {
                most = read;
            }
        }
        most
    }

    fn short_ways(&self, f: &Func) -> u32
        requires { Good f.now × Listed f.now self.now.blocks × Few self.now.words }
    {
        let mut short = 0;
        if self.in_place || self.blocks.start != 0 {
            return short;
        }
        for k in 0..self.blocks.len {
            let read = self.read_after(f, k);
            let lacks = (read.trailing_ones() as usize) < self.words.len;
            short |= ((lacks && has(self.blocks.next[k], 0)) as u32) << k;
        }
        short
    }

    /// Whether more lines leave a loop that lanes can't take than its tests add.
    fn gains(&self, f: &Func) -> bool
        requires {
            Good f.now
            × Listed f.now self.now.blocks
            × Few self.now.words
            × (self.now.tests.len ≤ MAX_TESTS)
        }
    {
        self.blocks.are_copied()
            && !count::is_short(f, &self.blocks)
            && steady::gains(f, &self.blocks, &self.words, &self.tests)
    }

    /// Whether the loop is to have a second version.
    pub fn find(&mut self, turns: &Loop) -> bool
        requires { Turns turns.now }
        ensures { T result → Chosen_ turns.now.f.now self.new }
    {
        let f = turns.f;
        if !self.blocks.list(turns) || !self.blocks.mark_copies(f) {
            return false;
        }
        let is_one_way = self.blocks.is_one_way();
        if !is_one_way && !self.blocks.are_copied() {
            return false;
        }
        self.blocks.mark_start(f);
        let Some(count) = count::find(f, &self.blocks) else {
            return false;
        };
        self.count = count;
        // A short run leaves for the loop's head.
        if count.is_loaded || !is_one_way {
            self.blocks.start = 0;
        }
        self.find_words(f);
        if self.words.len == 0 && self.blocks.are_copied() {
            return false;
        }
        let what = if self.in_place {
            Known::Owned
        } else {
            Known::Read
        };
        let spoiled = self.words.spoiled(f, &self.blocks);
        let read = fill(
            f,
            u32::MAX,
            &self.blocks,
            &self.words,
            what,
            &mut self.readable,
        );
        let most = if self.in_place || self.blocks.start != 0 {
            read
        } else {
            self.most_read(f)
        };
        let rooted = self.words.rooted(f, &self.blocks, most & !spoiled);
        self.words.keep(rooted);
        self.words.group();
        if self.words.len >= MANY_WORDS {
            self.count.least /= 4;
        }
        // With no guard to stand between, the way aside comes back by a first turn.
        if self.words.len == 0 {
            (self.in_place, self.blocks.start) = (true, 0);
        }
        fill(
            f,
            u32::MAX,
            &self.blocks,
            &self.words,
            what,
            &mut self.readable,
        );
        self.short = self.short_ways(f);
        self.renewed = fill(
            f,
            u32::MAX,
            &self.blocks,
            &self.words,
            Known::Stored,
            &mut self.held,
        );
        if !self.tests.find(f, &self.blocks, &self.words) {
            return false;
        }
        if !self.pays(f) {
            return false;
        }
        // A test that fails before the copy leaves for the loop's head.
        if self.blocks.start != 0 && self.tests.has_fixed() {
            return false;
        }
        let widens = is_one_way
            && steady::may_lose_tests(f, &self.blocks, &self.words, &self.tests, self.in_place);
        let gains = self.gains(f);
        if !widens && !gains {
            return false;
        }
        if gains && self.words.len < MANY_WORDS {
            self.count.least /= SOONER;
        }
        let tested = self.tests.blocks(f, &self.blocks);
        self.blocks.mark_tails(f, tested)
    }
}
