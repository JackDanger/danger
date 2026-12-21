// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops the jumps and `Set`s that no run reaches, and the branches that no run takes.

ghost { from Rattle.flat.specs.Deciding use Betters, IsReady };
ghost { from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed };
ghost { from Rattle.flat.specs.Passes.Pruning use IsKey, Opposes, is_idle };
ghost {
  from Rattle.flat.specs.Pruning use
    HasAimed, HasDropped, HasDroppedListed, HasMarked, HasTested, IsEntered, IsPassed, MayDrop,
    listed_if
};
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Program use is_jump_to };
ghost { from Rattle.flat_stages.specs.Building use falls_through };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };

use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;

#[derive(Drop)]
pub struct Pruner {
    /// The labels that a jump so far goes to.
    are_aimed: Table<bool>,
    /// For each label, the branch that is its one jump so far, or zero.
    tests: Table<u32>,
    dropped: Table<u32>,
}

impl Pruner {
    pub fn new() -> Pruner {
        Pruner {
            are_aimed: Table::new(),
            tests: Table::new(),
            dropped: Table::new(),
        }
    }

    pub fn run<level l>(&mut self, b: &mut Builder)
    where
        l >= 1,
        logic l
        requires { IsReady b.old }
        ensures betters { Betters b.old b.new }
        ensures keeps { b.new.variables ≡ b.old.variables }
    {
        self.are_aimed.fill(b.targets.len(), false);
        self.tests.fill(b.targets.len(), 0);
        self.dropped.clear();
        let (mut falls, mut passed) = (true, 0);
        for position in 0..b.position() {
            if !(falls & (passed == 0) & only_goes_on(b.op(position))) {
                (falls, passed) = self.mark(b, position, falls, passed);
            }
        }
        drop_listed(b, &self.dropped);
    }

    /// Says whether a run goes on from here to the next position, and which branch each such run
    /// has just taken, or zero.
    #[inline(always)]
    fn mark(&mut self, b: &Builder, position: u32, falls: bool, passed: u32) -> (bool, u32)
        requires {
            IsIndexed b.now
            × (position < length b.now.ops)
            × HasMarked b.now self.old falls passed position
        }
        ensures { HasMarked b.now self.new result.0 result.1 (position + 1) }
    {
        let op = b.at(position);
        let is_reached = falls | is_entered(b, &self.are_aimed, op);
        let taken = taken_before(b, &self.tests, op, falls, passed);
        let is_dropped = may_drop(b, position, is_reached, taken);
        note_test(
            b,
            &mut self.tests,
            &self.are_aimed,
            op,
            position,
            is_dropped,
        );
        aim(b, &mut self.are_aimed, op, is_dropped);
        list(&mut self.dropped, position, is_dropped);
        (is_reached & falls_through(op), taken_after(op, taken))
    }
}

#[inline(always)]
fn taken_before(_b: &Builder, tests: &Table<u32>, op: Op, falls: bool, passed: u32) -> u32
    requires { HasNamed _b.now op × (length tests.now ≡ length _b.now.targets) }
    ensures { IsPassed tests.now op falls passed result }
{
    match op.kind {
        Kind::Label if !falls => tests.item(op.c),
        Kind::Label | Kind::Loop => 0,
        _ => passed,
    }
}

#[inline(always)]
fn taken_after(op: Op, taken: u32) -> u32
    ensures { result ≡ cond (is_idle op.kind) taken 0 }
{
    match op.kind {
        Kind::Nothing | Kind::Constant | Kind::Label => taken,
        _ => 0,
    }
}

#[inline(always)]
fn note_test(
    _b: &Builder,
    tests: &mut Table<u32>,
    are_aimed: &Table<bool>,
    op: Op,
    position: u32,
    is_dropped: bool,
)
    requires {
        HasNamed _b.now op
        × (length tests.old ≡ length _b.now.targets)
        × (length are_aimed.now ≡ length _b.now.targets)
    }
    ensures { HasTested tests.old tests.new are_aimed.now op position is_dropped }
{
    if is_dropped {
        return;
    }
    match op.kind {
        Kind::Branch if !are_aimed.item(op.c) => tests.put(op.c, position),
        Kind::Jump | Kind::Branch => tests.put(op.c, 0),
        _ => {}
    }
}

#[inline(always)]
fn only_goes_on(op: Op) -> bool
    ensures {
        IsTrue result → (falls_through op ≡ true) × ((label : ℕ) → is_jump_to label op ≡ false)
    }
{
    !matches!(
        op.kind,
        Kind::Call | Kind::Return | Kind::Unreachable | Kind::Jump | Kind::Branch
    )
}

#[inline(always)]
fn list(dropped: &mut Table<u32>, position: u32, is_dropped: bool)
    ensures { dropped.new ≡ listed_if is_dropped dropped.old position }
{
    if is_dropped {
        dropped.push(position);
    }
}

#[inline(always)]
fn is_entered(_b: &Builder, are_aimed: &Table<bool>, op: Op) -> bool
    requires { HasNamed _b.now op × (length are_aimed.now ≡ length _b.now.targets) }
    ensures { IsEntered are_aimed.now op result }
{
    match op.kind {
        Kind::Label => are_aimed.item(op.c),
        Kind::Loop => true,
        _ => false,
    }
}

#[inline(always)]
fn aim(_b: &Builder, are_aimed: &mut Table<bool>, op: Op, is_dropped: bool)
    requires { HasNamed _b.now op × (length are_aimed.old ≡ length _b.now.targets) }
    ensures { HasAimed are_aimed.old are_aimed.new op is_dropped }
{
    if matches!(op.kind, Kind::Jump | Kind::Branch) && !is_dropped {
        are_aimed.put(op.c, true);
    }
}

#[inline(always)]
fn may_drop(b: &Builder, position: u32, is_reached: bool, taken: u32) -> bool
    requires { IsIndexed b.now × (position < length b.now.ops) × (taken < length b.now.ops) }
    ensures { IsTrue result → MayDrop b.now position is_reached taken }
{
    if !is_reached {
        matches!(b.op(position).kind, Kind::Set | Kind::Jump | Kind::Branch)
    } else {
        taken != 0 && opposes(b, taken, position)
    }
}

/// The second tests a word against the same constant, for the opposite.
fn opposes(b: &Builder, first: u32, second: u32) -> bool
    requires { IsIndexed b.now × (first < length b.now.ops) × (second < length b.now.ops) }
    ensures { IsTrue result → Opposes (program_of b.now) first second }
{
    let (one, other) = (b.at(first), b.at(second));
    let (key, own) = (b.op(one.b), b.op(other.b));
    other.kind == Kind::Branch
        && (one.a, one.width, one.x / 2) == (other.a, other.width, other.x / 2)
        && one.x % 2 != other.x % 2
        && b.op(one.a).class <= 8
        && is_key(one.b, key)
        && is_key(other.b, own)
        && key.c == own.c
        && key.d == own.d
}

#[inline(always)]
fn is_key(value: Value, op: Op) -> bool
    ensures { IsTrue result → IsKey value op }
{
    value != ANY && op.kind == Kind::Constant && op.class <= 8
}

#[inline(always)]
pub fn falls_through(op: Op) -> bool
    ensures { result ≡ falls_through op }
{
    match op.kind {
        Kind::Jump | Kind::Return | Kind::Unreachable => false,
        Kind::Call => op.x != FOR_GOOD,
        _ => true,
    }
}

fn drop_listed(b: &mut Builder, dropped: &Table<u32>)
    requires { (position : ℕ) → IsIn position dropped.now → position < length b.old.ops }
    ensures { HasDroppedListed b.old b.new dropped.now }
{
    for index in 0..dropped.len() {
        b.ops.put(dropped.item(index), NOTHING);
    }
}

pub fn drop_marked(b: &mut Builder, are_dropped: &Table<bool>)
    requires { length are_dropped.now ≡ length b.old.ops }
    ensures { HasDropped b.old b.new are_dropped.now (length b.old.ops) }
{
    for position in 0..b.position() {
        if are_dropped.item(position) {
            b.ops.put(position, NOTHING);
        }
    }
}
