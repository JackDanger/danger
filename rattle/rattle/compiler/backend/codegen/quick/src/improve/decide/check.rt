// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether new operations may stand for a span.

ghost {
  from Rattle.flat.specs.Deciding use
    Accepts, AgreeOn, AlwaysAgree, AreChecked, CanCheck, CanRun, Fits, HasTables, HoldSame,
    IsBeside, IsChecked, IsOwn, IsPlanned, IsUnaimed, LeaveSame, MayReplace, text_of
};
ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed };
ghost {
  from Rattle.flat.specs.Passes.Replacing use
    IsEarlierWord, IsExit, IsFresh, ReadsAlike, StartsWithPair, TestsPair, is_computed, is_inner
};
ghost {
  from Rattle.flat.types use improve-decide-orders-Cell as Cells, improve-decide-orders-End as Ends
};
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from RattleLemmas.Tests use IsTrue };

use super::orders::*;
use super::trace::{Span, bits_of, follow, held};
use super::uses::Uses;
use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;

pub fn may_replace<'a>(
    b: &'a Builder,
    fresh: &'a Table<Op>,
    start: u32,
    pair: Pair,
    uses: &Uses,
    cells: &mut Table<Cell>,
    new_cells: &mut Table<Cell>,
) -> bool
    requires {
        IsIndexed b.now
        × HasTables uses.now b.now
        × IsPlanned b.now fresh.now start
        × ((0 < start) × (length b.now.ops < 2 ^ 31))
    }
    ensures { IsTrue result → MayReplace b.now fresh.now start uses.now }
{
    let old = Span {
        b,
        ops: &b.ops,
        offset: start,
        start,
        len: fresh.len(),
        pair,
    };
    let new = Span {
        ops: fresh,
        offset: 0,
        ..old
    };
    accepts(&old, &new, uses, cells, new_cells)
}

fn accepts(
    old: &Span<'_>,
    new: &Span<'_>,
    uses: &Uses,
    cells: &mut Table<Cell>,
    new_cells: &mut Table<Cell>,
) -> bool
    requires { CanCheck old.now new.now uses.now × (0 < old.now.len) }
    ensures { IsTrue result → Accepts old.now new.now uses.now }
{
    if !starts_with_pair(old) {
        return false;
    } else if !has_places(old, new, uses) {
        return false;
    }
    always_agrees(old, new, uses, cells, new_cells)
}

fn always_agrees(
    old: &Span<'_>,
    new: &Span<'_>,
    uses: &Uses,
    cells: &mut Table<Cell>,
    new_cells: &mut Table<Cell>,
) -> bool
    requires { CanCheck old.now new.now uses.now × CanRun old.now × CanRun new.now }
    ensures { IsTrue result → AlwaysAgree old.now new.now uses.now }
{
    if !agrees(old, new, uses, Order::Less, cells, new_cells) {
        return false;
    } else if !agrees(old, new, uses, Order::Equal, cells, new_cells) {
        return false;
    } else if !agrees(old, new, uses, Order::Greater, cells, new_cells) {
        return false;
    } else if !is_floats(old.pair.family) {
        return true;
    }
    agrees(old, new, uses, Order::Unordered, cells, new_cells)
}

fn starts_with_pair(old: &Span<'_>) -> bool
    requires { Fits old.now × IsOwn old.now × (0 < old.now.len) }
    ensures { IsTrue result → StartsWithPair (text_of old.now) × CanRun old.now }
{
    let (op, pair) = (old.op(old.start), old.pair);
    let compares_floats = old.op(op.a).class == FLOAT || old.op(op.b).class == FLOAT;
    op.kind == Kind::Branch
        && op.a == pair.left
        && op.b == pair.right
        && op.width == pair.width
        && compares_floats == is_floats(pair.family)
}

fn has_places(old: &Span<'_>, new: &Span<'_>, uses: &Uses) -> bool
    requires { CanCheck old.now new.now uses.now }
    ensures { IsTrue result → AreChecked old.now new.now uses.now (old.now.start + old.now.len) }
{
    for position in old.start..old.end() {
        if !is_place(old, new, uses, position) {
            return false;
        }
    }
    true
}

#[inline(always)]
fn is_place(old: &Span<'_>, new: &Span<'_>, uses: &Uses, position: u32) -> bool
    requires {
        CanCheck old.now new.now uses.now
        × (old.now.start ≤ position)
        × (position < old.now.start + old.now.len)
    }
    ensures { IsTrue result → IsChecked old.now new.now uses.now position }
{
    let (op, fresh) = (old.op(position), new.op(position));
    is_inner(op, uses, old.start)
        && is_fresh(old, new, position, fresh)
        && (!uses.is_read_from(position, old.end()) || reads_alike(op, fresh))
}

/// It may be removed, and no run comes to it from before the span.
#[inline(always)]
pub fn is_inner(op: Op, uses: &Uses, start: u32) -> bool
    requires { op.kind ≡ Kinds.Label → op.c < length uses.now.first_jumps }
    ensures { IsTrue result → (is_inner op.kind ≡ true) × IsUnaimed uses.now start op }
{
    match op.kind {
        Kind::Label => !uses.is_aimed_before(op.c, start),
        kind => may_be_inner(kind),
    }
}

#[inline(always)]
pub fn may_be_inner(kind: Kind) -> bool
    ensures { IsTrue result → is_inner kind ≡ true }
{
    matches!(
        kind,
        Kind::Nothing
            | Kind::Constant
            | Kind::Get
            | Kind::Address
            | Kind::Alu
            | Kind::Multiply
            | Kind::Shift
            | Kind::Extend
            | Kind::Compare
            | Kind::ToFloat
            | Kind::Set
            | Kind::Unreachable
            | Kind::Label
            | Kind::Jump
            | Kind::Branch
    )
}

/// What reads the old value may read the new one.
fn reads_alike(op: Op, fresh: Op) -> bool
    ensures { IsTrue result → ReadsAlike op fresh }
{
    if op.kind == Kind::Constant {
        fresh.kind == Kind::Constant
            && fresh.c == op.c
            && fresh.d == op.d
            && fresh.class == op.class
    } else {
        op.kind != Kind::Set && is_computed(fresh.kind) && fresh.class <= op.class && op.class <= 8
    }
}

#[inline(always)]
fn is_computed(kind: Kind) -> bool
    ensures { result ≡ is_computed kind }
{
    matches!(kind, Kind::Compare | Kind::Alu | Kind::Multiply)
}

/// It is well formed where it is.
fn is_fresh(old: &Span<'_>, new: &Span<'_>, position: u32, op: Op) -> bool
    requires {
        Fits old.now
        × Fits new.now
        × IsBeside old.now new.now
        × (position < old.now.start + old.now.len)
    }
    ensures fresh { IsTrue result → IsFresh (text_of old.now) (text_of new.now) position op }
    ensures exists { IsTrue result → op.kind ≡ Kinds.Set → op.c < length old.now.b.now.variables }
{
    let is_bare = op.a == ANY && op.b == ANY && op.class <= 8;
    match op.kind {
        Kind::Nothing => is_bare,
        Kind::Constant => is_bare && bits_of(op) <= mask(op.class),
        Kind::Jump => is_bare && is_exit(old, op.c),
        Kind::Branch => tests_pair(old.pair, op) && is_exit(old, op.c),
        Kind::Compare => tests_pair(old.pair, op) && op.class == 1,
        Kind::Set => {
            op.b == ANY
                && op.c < old.b.variables.len()
                && !old.b.entry(op.c).is_float
                && is_earlier_word(new, position, op.a)
        }
        Kind::Alu | Kind::Multiply => {
            matches!(op.x, ADD | SUB)
                && matches!(op.width, 4 | 8)
                && op.class <= 8
                && is_earlier_word(new, position, op.a)
                && is_earlier_word(new, position, op.b)
        }
        _ => false,
    }
}

#[inline(always)]
fn tests_pair(pair: Pair, op: Op) -> bool
    ensures { IsTrue result → TestsPair pair op }
{
    let is_straight = op.a == pair.left && op.b == pair.right;
    let is_swapped = op.a == pair.right && op.b == pair.left && op.width != 1;
    op.x < 16 && op.width == pair.width && (is_straight || is_swapped)
}

#[inline(always)]
fn is_earlier_word(new: &Span<'_>, position: u32, value: Value) -> bool
    requires { Fits new.now × (position < new.now.start + new.now.len) }
    ensures { IsTrue result → IsEarlierWord (text_of new.now) position value }
{
    if value < new.start || value >= position {
        return false;
    }
    let op = new.op(value);
    op.class <= 8 && (op.kind == Kind::Constant || is_computed(op.kind))
}

/// The old span jumps to the label, which is outside it.
fn is_exit(old: &Span<'_>, label: Label) -> bool
    requires { Fits old.now }
    ensures { IsTrue result → IsExit (text_of old.now) label }
{
    let mut is_aimed = false;
    for position in old.start..old.end() {
        let op = old.op(position);
        if op.c != label {
            continue;
        }
        match op.kind {
            Kind::Label => return false,
            Kind::Jump | Kind::Branch => is_aimed = true,
            _ => {}
        }
    }
    is_aimed
}

/// Both runs end alike, and leave the same in all that is read later.
fn agrees(
    old: &Span<'_>,
    new: &Span<'_>,
    uses: &Uses,
    order: Order,
    cells: &mut Table<Cell>,
    new_cells: &mut Table<Cell>,
) -> bool
    requires { CanCheck old.now new.now uses.now × CanRun old.now × CanRun new.now }
    ensures { IsTrue result → AgreeOn old.now new.now uses.now order }
{
    let end = follow(old, order, cells);
    let new_end = follow(new, order, new_cells);
    if !is_same_end(end, new_end) {
        return false;
    }
    for index in 0..old.len {
        if !leave_same(old, new, uses, cells, new_cells, index) {
            return false;
        }
    }
    true
}

#[inline(always)]
fn is_same_end(end: End, other: End) -> bool
    ensures { IsTrue result → (end ≡ other) × ((index : ℕ) → ¬ (end ≡ Ends.Stops index)) }
{
    match (end, other) {
        (End::Falls, End::Falls) => true,
        (End::Leaves(label), End::Leaves(own)) => label == own,
        _ => false,
    }
}

fn leave_same(
    old: &Span<'_>,
    new: &Span<'_>,
    uses: &Uses,
    cells: &Table<Cell>,
    new_cells: &Table<Cell>,
    index: u32,
) -> bool
    requires {
        CanCheck old.now new.now uses.now
        × (CanRun old.now × CanRun new.now)
        × ((length cells.now ≤ old.now.len) × (length new_cells.now ≤ old.now.len))
        × (index < old.now.len)
    }
    ensures { IsTrue result → LeaveSame old.now new.now uses.now cells.now new_cells.now index }
{
    let position = old.start + index;
    let (op, fresh) = (old.op(position), new.op(position));
    if op.kind != Kind::Constant && uses.is_read_from(position, old.end()) {
        // A run has skipped what comes after its last cell.
        let before = cells.item_if_any(index, Cell::Empty);
        if !is_same_word(before, new_cells.item_if_any(index, Cell::Empty)) {
            return false;
        }
    }
    hold_same(old, new, uses, cells, new_cells, op)
        && hold_same(old, new, uses, cells, new_cells, fresh)
}

#[inline(always)]
fn is_same_word(cell: Cell, other: Cell) -> bool
    ensures { IsTrue result → (bits : ℕ) × (cell ≡ Cells.Word bits) × (other ≡ Cells.Word bits) }
{
    match (cell, other) {
        (Cell::Word(bits), Cell::Word(own)) => bits == own,
        _ => false,
    }
}

/// If this sets a variable that is read elsewhere, both runs leave the same in it.
#[inline(always)]
fn hold_same(
    old: &Span<'_>,
    new: &Span<'_>,
    uses: &Uses,
    cells: &Table<Cell>,
    new_cells: &Table<Cell>,
    op: Op,
) -> bool
    requires {
        CanCheck old.now new.now uses.now
        × ((length cells.now ≤ old.now.len) × (length new_cells.now ≤ old.now.len))
        × (op.kind ≡ Kinds.Set → op.c < length old.now.b.now.variables)
    }
    ensures { IsTrue result → HoldSame old.now new.now uses.now cells.now new_cells.now op }
{
    if op.kind != Kind::Set || !uses.is_read_outside(op.c, old.start, old.end()) {
        return true;
    }
    match (held(old, cells, op.c), held(new, new_cells, op.c)) {
        (Some(bits), Some(own)) => bits == own,
        (None, None) => true,
        _ => false,
    }
}
