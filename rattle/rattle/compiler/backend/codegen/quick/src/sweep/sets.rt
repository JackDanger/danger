// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sets of variables: those that are live here, and a row for each label. Few are live at once, so a row lists only
//! its words that have a bit.

ghost {
  from Rattle.flat.specs.Sets use
    AreInside, AreSound, Covers, Drains, Held, IsClear, IsInside, IsSound, IsWithin, IsWordOf,
    Joins, Lists, cleared, empty, joined, kept_as, row_in, sets_of, with_bit
};
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use set };

use crate::table::Table;
use specializer::table::{EMPTY, Span};
use std::marker::Model;

/// The bits of 64 neighboring variables.
#[derive(Clone, Copy)]
pub struct Entry {
    word: u32,
    bits: u64,
}

#[derive(Drop)]
pub struct Sets {
    count: u32,
    /// A bit for each variable that is live here.
    here: Table<u64>,
    /// Each word of those that has a bit, and maybe others, in any order and number.
    marked: Table<u32>,
    /// Where each label's row is. Rows that have been replaced stay behind.
    spans: Table<Span>,
    entries: Table<Entry>,
    ghost invariant: {
        IsSound count here marked spans entries
    },
}

impl Model for Sets {
    ghost Value = { Held };

    ghost Sets = {
        λ count here marked spans entries. (count, here, marked, spans, entries)
    };
}

impl Sets {
    pub fn new() -> Sets {
        Sets {
            count: 0,
            here: Table::new(),
            marked: Table::new(),
            spans: Table::new(),
            entries: Table::new(),
        }
    }

    pub fn restart(&mut self, count: u32, labels: u32)
        requires { count < 2 ^ 31 }
        ensures { (sets_of self.new) ≡ empty count labels }
    {
        self.count = count;
        self.here.fill(count.div_ceil(64), 0);
        self.marked.clear();
        self.spans.fill(labels, EMPTY);
        self.entries.clear();
    }

    /// How many words the rows take, with those that stayed behind.
    #[inline(always)]
    pub fn size(&self) -> u32 {
        self.entries.len()
    }

    /// Says whether the variable was live.
    #[inline(always)]
    pub fn mark(&mut self, number: u32, is_live: bool) -> bool
        requires { number < (sets_of self.old).count }
        ensures marks { with_bit (sets_of self.old) number is_live (sets_of self.new) }
        ensures was { result ≡ (sets_of self.old).live number }
    {
        let (word, bit) = (number / 64, 1u64 << (number % 64));
        let old = self.here.item(word);
        let new = if is_live { old | bit } else { old & !bit };
        write(&mut self.here, &mut self.marked, word, new);
        old & bit != 0
    }

    #[inline(always)]
    #[inline(always)]
    pub fn has(&self, number: u32) -> bool
        ensures { result ≡ (sets_of self.now).live number }
    {
        super::crossing::has(&self.here, number)
    }

    pub fn forget(&mut self)
        ensures { (sets_of self.new) ≡ cleared (sets_of self.old) }
    {
        clear(&mut self.here, &mut self.marked);
    }

    /// Adds the label's row to what is live here.
    #[inline(always)]
    pub fn add(&mut self, label: u32)
        requires { label < (sets_of self.old).labels }
        ensures { joined (sets_of self.old) label (sets_of self.new) }
    {
        let span = self.spans.item(label);
        join(&mut self.here, &mut self.marked, &self.entries, span);
    }

    #[inline(always)]
    pub fn save(&mut self, label: u32)
        requires { label < (sets_of self.old).labels }
        ensures { kept_as (sets_of self.old) label (sets_of self.new) }
    {
        let span = drain(&mut self.here, &mut self.marked, &mut self.entries);
        self.spans.put(label, span);
        join(&mut self.here, &mut self.marked, &self.entries, span);
    }

    /// The same. It says whether the row has changed.
    pub fn replace(&mut self, label: u32) -> bool
        requires { label < (sets_of self.old).labels }
        ensures saves { kept_as (sets_of self.old) label (sets_of self.new) }
        ensures same { result ≡ false → (sets_of self.old).rows label ≡ (sets_of self.old).live }
    {
        let old = self.spans.item(label);
        let has_all_old = is_within(&self.here, &self.entries, old);
        let new = drain(&mut self.here, &mut self.marked, &mut self.entries);
        join(&mut self.here, &mut self.marked, &self.entries, old);
        let had_all_new = is_within(&self.here, &self.entries, new);
        clear(&mut self.here, &mut self.marked);
        self.spans.put(label, new);
        join(&mut self.here, &mut self.marked, &self.entries, new);
        !(has_all_old && had_all_new)
    }

    /// Drops the rows that stayed behind.
    pub fn compact(&mut self)
        ensures { sets_of self.new ≡ sets_of self.old }
    {
        self.entries = compacted(&mut self.spans, &self.entries);
    }

    /// How many words to look at to find every live variable.
    #[inline(always)]
    pub fn marked(&self) -> u32
        ensures { (result ≡ length (sets_of self.now).marked) × Lists (sets_of self.now) }
    {
        self.marked.len()
    }

    #[inline(always)]
    pub fn marked_word(&self, index: u32) -> (u32, u64)
        requires { index < length (sets_of self.now).marked }
        ensures { IsWordOf (sets_of self.now) index result.0 result.1 }
    {
        let word = self.marked.item(index);
        (word, self.here.item(word))
    }
}

#[inline(always)]
fn write(here: &mut Table<u64>, marked: &mut Table<u32>, word: u32, bits: u64)
    requires { Covers marked.old here.old × (word < length here.old) }
    ensures covers { Covers marked.new here.new }
    ensures writes { here.new ≡ set here.old word bits }
{
    let old = here.item(word);
    here.put(word, bits);
    if old == 0 && bits != 0 {
        marked.push(word);
        // A word that loses its bits and gains others is listed again.
        if marked.len() / 2 > here.len() {
            list_again(here, marked);
        }
    }
}

fn list_again(here: &Table<u64>, marked: &mut Table<u32>)
    ensures { Covers marked.new here.now }
{
    marked.clear();
    for word in 0..here.len() {
        if here.item(word) != 0 {
            marked.push(word);
        }
    }
}

#[inline(always)]
fn clear(here: &mut Table<u64>, marked: &mut Table<u32>)
    requires { Covers marked.old here.old }
    ensures clear { IsClear here.new × (length here.new ≡ length here.old) }
    ensures none { marked.new ≡ [] }
{
    for index in 0..marked.len() {
        here.put(marked.item(index), 0);
    }
    marked.clear();
}

/// Moves the words that have a bit to the end of the entries, each of them once.
#[inline(always)]
fn drain(here: &mut Table<u64>, marked: &mut Table<u32>, entries: &mut Table<Entry>) -> Span
    requires { Covers marked.old here.old }
    ensures clear { IsClear here.new × (length here.new ≡ length here.old) }
    ensures none { marked.new ≡ [] }
    ensures drains { Drains here.old entries.old entries.new result }
{
    let start = entries.len();
    for index in 0..marked.len() {
        let word = marked.item(index);
        let bits = here.item(word);
        if bits != 0 {
            entries.push(Entry { word, bits });
            here.put(word, 0);
        }
    }
    marked.clear();
    entries.since(start)
}

#[inline(always)]
fn join(here: &mut Table<u64>, marked: &mut Table<u32>, entries: &Table<Entry>, span: Span)
    requires covers { Covers marked.old here.old }
    requires inside { IsInside (length here.old) entries.now span }
    ensures covers { Covers marked.new here.new × (length here.new ≡ length here.old) }
    ensures joins { Joins here.old here.new entries.now span.start span.len }
{
    for index in 0..span.len {
        let it = entries.later(span.start, index);
        let bits = here.item(it.word) | it.bits;
        write(here, marked, it.word, bits);
    }
}

fn is_within(here: &Table<u64>, entries: &Table<Entry>, span: Span) -> bool
    requires { IsInside (length here.now) entries.now span }
    ensures { IsTrue result → IsWithin here.now entries.now span.start span.len }
{
    for index in 0..span.len {
        let it = entries.later(span.start, index);
        let bits = here.item(it.word);
        if bits | it.bits != bits {
            return false;
        }
    }
    true
}

fn compacted(spans: &mut Table<Span>, entries: &Table<Entry>) -> Table<Entry>
    requires { AreInside spans.old (length entries.now) }
    ensures inside { AreInside spans.new (length result) × (length spans.new ≡ length spans.old) }
    ensures same { row_in spans.new result ≡ row_in spans.old entries.now }
    ensures sound {
        (count words : ℕ) → AreSound count words entries.now → AreSound count words result
    }
{
    let mut kept = Table::new();
    for label in 0..spans.len() {
        let (span, start) = (spans.item(label), kept.len());
        for index in 0..span.len {
            kept.push(entries.later(span.start, index));
        }
        spans.put(label, kept.since(start));
    }
    kept
}
