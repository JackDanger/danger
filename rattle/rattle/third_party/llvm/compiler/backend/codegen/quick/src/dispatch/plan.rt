//===- LowerSwitch.cpp - Eliminate Switch instructions --------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Finds the chains, and writes a search for each. `check.rt` has the last word.

ghost { from Rattle.flat.specs.Deciding use IsReady };
ghost {
  from Rattle.flat.specs.Dispatching use
    CanCheck, CanPlan, CanWrite, HasTables, IsPart, IsWithin, OnlyWrites, WritesFew, head_at,
    searches_of
};
ghost { from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed };
ghost { from Rattle.x64_backend.specs.Statements.Keys use IsRising };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::improve::decide::{bits_of, constant};
use crate::table::Table;
use flat_ir::*;
use limits::{FEWEST_SEARCHED_KEYS, FEWEST_SHARED_KEYS, MAX_JUMP_TABLE_KEYS, TESTED_GROUPS};
use std::ops::Range;
use x64_backend::rising;

/// With more operations or labels than this, the function would be too large for later passes.
const ROOM: u32 = 1 << 30;

/// A key, and the label of the tests among which it is, or `NONE` for the first ones.
type Case = (u128, Label);

/// Some of the cases, and the numbers that may come to them.
#[derive(Clone, Copy)]
struct Part {
    first: usize,
    end: usize,
    least: u128,
    most: u128,
}

/// The search that goes before a position.
#[derive(Clone, Copy)]
pub struct Head {
    pub offset: u32,
    pub len: u32,
    /// The number that it looks up. After `end_at`, this is that end.
    pub value: Value,
    pub width: u8,
}

const NO_HEAD: Head = Head {
    offset: 0,
    len: 0,
    value: ANY,
    width: 8,
};

/// The search that is being written.
#[derive(Clone, Copy)]
struct Writing {
    start: u32,
    offset: u32,
    base: u32,
    value: Value,
    width: u8,
    /// Where numbers go that no key matches, and those of the first tests.
    default: Label,
    out: Label,
    /// The last tests, which send on what they don't match.
    last: Label,
    /// No other number comes, so it may go anywhere.
    is_complete: bool,
}

#[derive(Drop)]
pub struct Plan {
    pub ops: Table<Op>,
    pub heads: Table<Head>,
    /// Where each operation goes, and the end.
    pub shifts: Table<u32>,
    /// Where each old label is, which is checked before it is relied on.
    pub places: Table<u32>,
    pub first_label: Label,
    /// The start of each new label's search, and how far into it the label is.
    pub landings: Table<(u32, u32)>,
    /// The labels of chains that have been dealt with.
    are_done: Table<bool>,
}

impl Plan {
    pub fn new() -> Plan {
        Plan {
            ops: Table::new(),
            heads: Table::new(),
            shifts: Table::new(),
            places: Table::new(),
            first_label: 0,
            landings: Table::new(),
            are_done: Table::new(),
        }
    }

    #[inline(always)]
    pub fn shifted(&self, position: u32) -> u32
        requires { HasTables self.now × (position ≤ length self.now.heads) }
        ensures { result ≡ (searches_of self.now).shift position }
    {
        self.shifts.item(position)
    }

    #[inline(always)]
    pub fn head(&self, start: u32) -> Head
        requires { start < length self.now.heads }
        ensures { result ≡ head_at self.now start }
    {
        self.heads.item(start)
    }

    /// Nothing goes before the end.
    #[inline(always)]
    pub fn len_at(&self, start: u32) -> u32
        ensures { result ≡ (searches_of self.now).len start }
    {
        if start < self.heads.len() {
            self.head(start).len
        } else {
            0
        }
    }

    pub fn landing(&self, label: Label) -> Option<(u32, u32)>
        ensures {
            IfSome result λ it.
              (self.now.first_label ≤ label)
              × (label - self.now.first_label < length self.now.landings)
              × (it.0 ≡ (searches_of self.now).owner label)
              × (it.1 ≡ (searches_of self.now).landing label)
        }
    {
        if label < self.first_label {
            return None;
        }
        self.landings.find(label - self.first_label)
    }

    /// Says whether any chain is long enough.
    pub fn make(&mut self, b: &Builder) -> bool
        requires { IsReady b.now }
        ensures { IsTrue result → CanCheck b.now self.new }
    {
        self.restart(b);
        if !has_long_chain(b, &self.places) {
            return false;
        }
        self.heads.fill(b.position(), NO_HEAD);
        self.shifts.fill(b.position() + 1, 0);
        let mut is_in_chain = false;
        for position in 0..b.position() {
            is_in_chain = self.visit(b, position, is_in_chain);
            self.place(position);
        }
        self.place(b.position());
        self.ops.len() > 0
    }

    /// Labels the tests of arms with many keys, so that a search can go to each.
    pub fn label_tests(&mut self, b: &Builder) -> bool
        requires { IsReady b.now }
        ensures { IsTrue result → CanCheck b.now self.new }
    {
        if !has_arm_with_many_keys(b) {
            return false;
        }
        self.begin(b);
        let mut last = b.at(0);
        for position in 0..b.position() {
            let op = b.at(position);
            if tests_again(b, last, op) && self.has_room() {
                self.label_test(position, op);
            }
            last = latest(last, op);
            self.place(position);
        }
        self.place(b.position());
        true
    }

    fn label_test(&mut self, start: u32, test: Op)
        requires {
            IsWithin self.old 0 × (self.old.first_label < 2 ^ 31) × (start < length self.old.heads)
        }
        ensures { OnlyWrites self.old self.new × IsWithin self.new 8 }
    {
        let label = self.label(start);
        let head = Head {
            offset: self.ops.push(marker(Kind::Label, label, 0)),
            len: 1,
            value: test.a,
            width: test.width,
        };
        self.land(label, start, 0);
        self.heads.put(start, head);
    }

    pub fn begin(&mut self, b: &Builder)
        requires { IsReady b.now }
        ensures { CanPlan b.now self.new }
    {
        self.restart(b);
        self.heads.fill(b.position(), NO_HEAD);
        self.shifts.fill(b.position() + 1, 0);
    }

    fn restart(&mut self, b: &Builder)
        requires { IsIndexed b.now }
        ensures {
            (length self.new.places ≡ length b.now.targets)
            × (length self.new.are_done ≡ length b.now.targets)
            × (self.new.first_label ≡ length b.now.targets)
            × ((self.new.ops ≡ []) × (self.new.landings ≡ []))
        }
    {
        self.ops.clear();
        self.landings.clear();
        self.first_label = b.targets.len();
        self.are_done.fill(b.targets.len(), false);
        self.places.fill(b.targets.len(), NONE);
        find_places(b, &mut self.places);
    }

    #[inline(always)]
    pub fn place(&mut self, position: u32)
        requires { (position < length self.old.shifts) × (position < 2 ^ 31) × IsWithin self.old 8 }
        ensures { OnlyWrites self.old self.new × IsWithin self.new 8 }
    {
        self.shifts.put(position, position + self.ops.len());
    }

    #[inline(always)]
    pub fn has_room(&self) -> bool
        ensures { IsTrue result → IsWithin self.now 0 }
    {
        self.ops.len() <= ROOM && self.landings.len() <= ROOM
    }

    /// Says whether the next position is in a chain that has been dealt with.
    #[inline(always)]
    fn visit(&mut self, b: &Builder, position: u32, is_in_chain: bool) -> bool
        requires { CanPlan b.now self.old × (position < length b.now.ops) }
        ensures { OnlyWrites self.old self.new × IsWithin self.new 8 }
    {
        let op = b.at(position);
        match op.kind {
            Kind::Nothing | Kind::Constant => is_in_chain,
            Kind::Label => self.are_done.item(op.c),
            Kind::Branch if !may_be_key_test(b, op) => false,
            Kind::Branch => (is_in_chain || self.add(b, position)) && op.x == EQUAL,
            _ => false,
        }
    }

    /// Says whether the chain that starts here is long enough.
    fn add(&mut self, b: &Builder, start: u32) -> bool
        requires { CanPlan b.now self.old × (start < length b.now.ops) }
        ensures { OnlyWrites self.old self.new × IsWithin self.new 8 }
    {
        if !self.has_room() || !is_long(b, &self.places, start) {
            return false;
        }
        let (cases, default) = cases(b, &self.places, &mut self.are_done, start);
        let Some(&(_, last)) = cases.last() else {
            return true;
        };
        let cases = rising(cases);
        let (first, offset) = (b.at(start), self.ops.len());
        if cases.len() < FEWEST_SEARCHED_KEYS as usize {
            return true;
        }
        let writing = Writing {
            start,
            offset,
            base: start + offset,
            value: self.shifts.item(first.a),
            width: first.width,
            default,
            out: self.label(start),
            last,
            is_complete: leads_nowhere(b, &self.places, default),
        };
        self.search(writing, &cases);
        let head = Head {
            offset,
            len: self.ops.len() - offset,
            value: first.a,
            width: first.width,
        };
        self.heads.put(start, head);
        true
    }

    /// Halves the cases until each part has one.
    fn search(&mut self, writing: Writing, cases: &[Case])
        requires { CanWrite self.old writing 8 }
        requires cases { (0 < length cases.now) × IsRising cases.now }
        ensures { OnlyWrites self.old self.new × IsWithin self.new 8 }
    {
        let mut later: Vec<(Label, Part)> = Vec::new();
        let mut part = Part {
            first: 0,
            end: cases.len(),
            least: 0,
            most: mask(writing.width) as u128,
        };
        'parts: while self.has_room() {
            if let Some(keys) = dense(cases, part) {
                self.count_up(writing, cases, part.first, keys);
            } else if let Some((lower, upper)) = halves(cases, part) {
                let label = self.split(writing, cases, upper);
                if let Some(label) = label {
                    later.push((label, upper));
                }
                part = lower;
                continue;
            } else {
                self.finish(writing, cases, part);
            }
            let Some((label, upper)) = later.pop() else {
                return self.bind(writing, writing.out);
            };
            self.bind(writing, label);
            part = upper;
        }
    }

    /// Tests each number in turn, which the emitter writes as a table.
    fn count_up(&mut self, writing: Writing, cases: &[Case], first: usize, keys: Range<u128>)
        requires { CanWrite self.old writing 0 }
        ensures { OnlyWrites self.old self.new × IsWithin self.new 3 }
    {
        let (mut next, mut hint, mut other) = (first, STARTS_TABLE, writing.default);
        for key in keys {
            if !self.has_room() {
                return;
            }
            let mut to = other;
            if let Some(&(own, label)) = cases.get(next)
                && own == key
            {
                (to, next) = (or_out(writing, label), next + 1);
            }
            if writing.is_complete {
                other = to;
            }
            self.test(writing, EQUAL, key, to, hint);
            hint = IN_TABLE;
        }
        self.ops.push(marker(Kind::Jump, writing.default, 0));
    }

    /// Sends the upper half's numbers on, and gives their label unless that decides it.
    fn split(&mut self, writing: Writing, cases: &[Case], upper: Part) -> Option<Label>
        requires { CanWrite self.old writing 0 × IsPart (length cases.now) upper }
        ensures { WritesFew self.old self.new 2 }
    {
        let (key, label) = cases[upper.first];
        if key == upper.most || upper.end - upper.first == 1 && label == writing.last {
            self.test(writing, ABOVE_OR_EQUAL, key, or_out(writing, label), 0);
            return None;
        }
        let label = self.label(writing.start);
        self.test(writing, ABOVE_OR_EQUAL, upper.least, label, 0);
        Some(label)
    }

    fn finish(&mut self, writing: Writing, cases: &[Case], part: Part)
        requires { CanWrite self.old writing 0 × IsPart (length cases.now) part }
        ensures { WritesFew self.old self.new 3 }
    {
        let (key, label) = cases[part.first];
        if part.least != part.most && label != writing.last {
            self.test(writing, NOT_EQUAL, key, writing.default, 0);
        }
        self.ops.push(marker(Kind::Jump, or_out(writing, label), 0));
    }

    fn test(&mut self, writing: Writing, condition: u8, key: u128, label: Label, hint: u32)
        requires { CanWrite self.old writing 1 }
        ensures { WritesFew self.old self.new 2 × (self.new.landings ≡ self.old.landings) }
    {
        let index = self.ops.push(constant((key % (1 << 64)) as u64)) - writing.offset;
        let key = writing.base + index;
        let test = op(
            Kind::Branch,
            writing.width,
            condition,
            1,
            writing.value,
            key,
        );
        self.ops.push(Op {
            c: label,
            d: hint,
            ..test
        });
    }

    pub fn label(&mut self, start: u32) -> Label
        requires { (length self.old.landings ≤ 2 ^ 30) × (self.old.first_label < 2 ^ 31) }
        ensures { WritesFew self.old self.new 0 }
    {
        self.first_label + self.landings.push((start, NONE))
    }

    fn bind(&mut self, writing: Writing, label: Label)
        requires { writing.offset ≤ length self.old.ops }
        ensures { WritesFew self.old self.new 1 }
    {
        let index = self.ops.push(marker(Kind::Label, label, 0)) - writing.offset;
        self.land(label, writing.start, index);
    }

    pub fn land(&mut self, label: Label, start: u32, index: u32)
        ensures { WritesFew self.old self.new 0 × (self.new.ops ≡ self.old.ops) }
    {
        if self.landing(label).is_some() {
            self.landings.put(label - self.first_label, (start, index));
        }
    }

    /// These operations go before `start`, and stand for those up to `end`.
    pub fn end_at(&mut self, start: u32, len: u32, offset: u32, end: u32)
        requires { start < length self.old.heads }
        ensures { WritesFew self.old self.new 0 × (self.new.landings ≡ self.old.landings) }
    {
        let head = Head {
            offset,
            len,
            value: end,
            width: 8,
        };
        self.heads.put(start, head);
    }
}

#[inline(always)]
fn or_out(writing: Writing, label: Label) -> Label {
    if label == NONE { writing.out } else { label }
}

#[inline(always)]
fn may_be_key_test(b: &Builder, op: Op) -> bool
    requires { HasNamed b.now op }
{
    if !matches!(op.x, EQUAL | NOT_EQUAL) || op.b == ANY {
        return false;
    }
    let key = b.op(op.b);
    key.kind == Kind::Constant && key.class <= 8 && b.op(op.a).class <= 8
}

/// No fewer than there are branches.
fn jump_count(b: &Builder) -> u32 {
    let mut count = 0u32;
    for label in 0..b.targets.len() {
        count = count.saturating_add(b.targets.item(label).jumps);
    }
    count
}

fn leads_nowhere(b: &Builder, places: &Table<u32>, label: Label) -> bool
    requires { IsIndexed b.now }
{
    let Some(place) = places.find(label) else {
        return false;
    };
    for position in place..b.position() {
        match b.at(position).kind {
            Kind::Nothing | Kind::Constant | Kind::Label => {}
            kind => return kind == Kind::Unreachable,
        }
    }
    false
}

/// No fewer than the tests of any one value, or zero if the function has too few for a chain.
pub fn most_tests(b: &Builder) -> u32
    requires { IsIndexed b.now }
{
    if jump_count(b) < FEWEST_SEARCHED_KEYS {
        return 0;
    }
    let (mut counts, mut all, mut most) = ([0u32; TESTED_GROUPS], 0u32, 0);
    for position in 0..b.position() {
        let op = b.at(position);
        if op.kind == Kind::Branch && may_be_key_test(b, op) {
            let group = op.a as usize % TESTED_GROUPS;
            counts[group] = counts[group].saturating_add(1);
            most = most.max(counts[group]);
            all = all.saturating_add(1);
        }
    }
    if all < FEWEST_SEARCHED_KEYS { 0 } else { most }
}

/// The last operation that does something.
#[inline(always)]
fn latest(last: Op, op: Op) -> Op {
    if matches!(op.kind, Kind::Nothing | Kind::Constant) {
        last
    } else {
        op
    }
}

/// It tests for another key of the same arm.
#[inline(always)]
fn tests_again(b: &Builder, last: Op, op: Op) -> bool
    requires { HasNamed b.now op }
{
    (last.kind, last.x, last.a, last.width) == (Kind::Branch, EQUAL, op.a, op.width)
        && op.kind == Kind::Branch
        && may_be_key_test(b, op)
}

fn has_arm_with_many_keys(b: &Builder) -> bool
    requires { IsIndexed b.now }
{
    let (mut last, mut left) = (b.at(0), FEWEST_SHARED_KEYS);
    for position in 0..b.position() {
        let op = b.at(position);
        match op.kind {
            Kind::Nothing | Kind::Constant => {}
            Kind::Branch if !tests_again(b, last, op) => (last, left) = (op, FEWEST_SHARED_KEYS),
            Kind::Branch if left > 2 => (last, left) = (op, left - 1),
            Kind::Branch => return true,
            _ => last = NOTHING,
        }
    }
    false
}

fn find_places(b: &Builder, places: &mut Table<u32>)
    requires { IsIndexed b.now × (length places.old ≡ length b.now.targets) }
    ensures { length places.new ≡ length places.old }
{
    for position in 0..b.position() {
        let op = b.at(position);
        if op.kind == Kind::Label {
            places.put(op.c, position);
        }
    }
}

fn has_long_chain(b: &Builder, places: &Table<u32>) -> bool
    requires { IsIndexed b.now × (length places.now ≡ length b.now.targets) }
{
    for position in 0..b.position() {
        let op = b.at(position);
        if op.kind == Kind::Branch && may_be_key_test(b, op) && is_long(b, places, position) {
            return true;
        }
    }
    false
}

/// The numbers from the part's first key to its last, if enough of them are keys.
fn dense(cases: &[Case], part: Part) -> Option<Range<u128>>
    requires { IsRising cases.now × IsPart (length cases.now) part }
{
    let count = (part.end - part.first) as u128;
    let (first, last) = (cases[part.first].0, cases[part.end - 1].0);
    let span = last - first;
    if count >= FEWEST_SEARCHED_KEYS as u128
        && span < MAX_JUMP_TABLE_KEYS
        && 2 * span < 5 * count
        && last < 1 << 31
    {
        Some(first..last + 1)
    } else {
        None
    }
}

fn halves(cases: &[Case], part: Part) -> Option<(Part, Part)>
    requires { IsRising cases.now × IsPart (length cases.now) part }
    ensures { IfSome result λ it. IsPart (length cases.now) it.0 × IsPart (length cases.now) it.1 }
{
    let count = part.end - part.first;
    if count < 2 {
        return None;
    }
    let middle = part.first + count / 2;
    let key = cases[middle].0;
    let lower = Part {
        end: middle,
        most: key - 1,
        ..part
    };
    let upper = Part {
        first: middle,
        least: key,
        ..part
    };
    Some((lower, upper))
}

/// Where a number that isn't this operation's key goes next, if the chain goes on.
#[inline(always)]
fn next_in_chain(b: &Builder, places: &Table<u32>, first: Op, position: u32) -> Option<u32>
    requires {
        IsIndexed b.now × (length places.now ≡ length b.now.targets) × (position < length b.now.ops)
    }
    ensures { IfSome result λ it. it < length b.now.ops }
{
    let op = b.at(position);
    let next = match op.kind {
        Kind::Nothing | Kind::Constant | Kind::Label => position + 1,
        Kind::Branch if op.a == first.a && op.width == first.width && may_be_key_test(b, op) => {
            if op.x == EQUAL {
                position + 1
            } else {
                places.item(op.c)
            }
        }
        _ => return None,
    };
    if position < next && next < b.position() {
        Some(next)
    } else {
        None
    }
}

fn is_long(b: &Builder, places: &Table<u32>, start: u32) -> bool
    requires {
        IsIndexed b.now × (length places.now ≡ length b.now.targets) × (start < length b.now.ops)
    }
{
    let (first, mut position, mut left) = (b.at(start), start, FEWEST_SEARCHED_KEYS);
    while let Some(next) = next_in_chain(b, places, first, position) {
        if b.op(position).kind == Kind::Branch {
            if left <= 1 {
                return true;
            }
            left -= 1;
        }
        position = next;
    }
    false
}

/// The keys up to the chain's last label, and that label. The chain ends where other code joins, or an
/// earlier chain has been.
fn cases(
    b: &Builder,
    places: &Table<u32>,
    are_done: &mut Table<bool>,
    start: u32,
) -> (Vec<Case>, Label)
    requires {
        IsIndexed b.now
        × (length places.now ≡ length b.now.targets)
        × (length are_done.old ≡ length b.now.targets)
        × (start < length b.now.ops)
    }
    ensures { length are_done.new ≡ length are_done.old }
{
    let (first, mut position) = (b.at(start), start);
    let (mut cases, mut label, mut kept) = (Vec::new(), NONE, 0);
    while let Some(next) = next_in_chain(b, places, first, position) {
        let op = b.at(position);
        if op.kind == Kind::Branch {
            let key = bits_of(b.op(op.b)) & mask(first.width);
            cases.push((key as u128, label));
        } else if op.kind == Kind::Label {
            (label, kept) = (op.c, cases.len());
            if b.targets.item(label).jumps > 1 || are_done.item(label) {
                break;
            }
            are_done.put(label, true);
        }
        position = next;
    }
    cases.truncate(kept);
    (cases, label)
}
