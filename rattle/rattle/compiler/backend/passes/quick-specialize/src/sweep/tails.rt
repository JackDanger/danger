// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Returns at once where a variable is set only to be returned. A caller can then send each return
//! to its own arm.

ghost {
  from Rattle.specializer.specs.Internal.Nested.Tails use
    AreRight, Cover, IsRewritten, IsSunk, Lands, LeadsBy, PointBack, PointsBelow, entry_at,
    entry_from
};
ghost { from Rattle.specializer.types use code-Instruction as Instruction };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::code::{CONSTANT, Instruction, Op, instruction, marker};
use crate::table::{NONE, Table};

#[derive(Drop)]
pub struct Tails {
    /// What control returns from each position on, without doing anything else: a variable, or from
    /// `CONSTANT` on the value of a row.
    from: Table<u32>,
    /// The same after the end of the block or switch that starts at each position.
    after: Table<u32>,
}

impl Tails {
    #[never_panics]
    pub fn new() -> Self {
        Tails {
            from: Table::new(),
            after: Table::new(),
        }
    }
}

#[never_panics]
pub(crate) fn sink(code: &mut Table<Instruction>, tails: &mut Tails)
    requires { PointBack code.old }
    ensures { IsSunk code.old code.new }
{
    if ends_at_join(code.as_slice()) {
        propose(code, tails);
        if are_right(code, tails) {
            rewrite(code, tails);
        }
    }
}

/// A quick test, which most functions fail.
#[never_panics]
pub(crate) fn ends_at_join(code: &[Instruction]) -> bool {
    let mut rows = code.iter().rev().map(|it| it.op);
    matches!(rows.find(|op| !matches!(*op, Op::EndStorage)), Some(Op::Return))
        && matches!(rows.find(|op| !matches!(*op, Op::EndStorage | Op::Nothing)), Some(Op::Get))
        && matches!(
            rows.next(),
            Some(Op::EndSwitch | Op::EndBlock | Op::EndStorage | Op::Nothing)
        )
}

#[never_panics]
fn propose(code: &Table<Instruction>, tails: &mut Tails)
    requires { PointBack code.now }
    ensures { Cover tails.new (length code.now) }
{
    let len = code.len();
    tails.from.fill(len, NONE);
    tails.after.fill(len, NONE);
    let mut next = NONE;
    for later in 0..len {
        let here = code.from_end(later);
        let it = code.item(here);
        if matches!(it.op, Op::EndBlock | Op::EndSwitch) {
            tails.after.put(it.c, next);
        }
        next = returned(tails, it, here, next);
        tails.from.put(here, next);
    }
}

#[never_panics]
fn are_right(code: &Table<Instruction>, tails: &Tails) -> bool
    requires starts { PointBack code.now }
    requires rows { Cover tails.now (length code.now) }
    ensures { IsTrue result → AreRight code.now tails.now (length code.now) }
{
    for here in 0..code.len() {
        let (it, next) = (code.item(here), following(code, tails, here));
        let own = returned(tails, it, here, next);
        if entry(&tails.from, here) != own {
            return false;
        }
        if !lands(tails, it, next) {
            return false;
        }
    }
    true
}

/// What the row's entry has to be, given the next one's.
#[inline(always)]
#[never_panics]
fn returned(tails: &Tails, it: Instruction, here: u32, next: u32) -> u32
    requires { PointsBelow (length tails.now.after) it }
    ensures { (code : List Instruction) → LeadsBy code tails.now it here next result }
{
    match it.op {
        Op::Nothing | Op::EndStorage | Op::EndBlock | Op::EndSwitch => next,
        Op::Case | Op::Exit => entry(&tails.after, it.c),
        Op::Get if it.c < CONSTANT && here < CONSTANT - 1 && next == CONSTANT + here => it.c,
        Op::Return if it.a < CONSTANT => CONSTANT + it.a,
        _ => NONE,
    }
}

#[inline(always)]
#[never_panics]
fn lands(tails: &Tails, it: Instruction, next: u32) -> bool
    requires { PointsBelow (length tails.now.after) it }
    ensures { IsTrue result → Lands tails.now it next }
{
    match it.op {
        Op::EndBlock | Op::EndSwitch => entry(&tails.after, it.c) == next,
        Op::EndLoop => entry(&tails.after, it.c) == NONE,
        _ => true,
    }
}

#[inline(always)]
#[never_panics]
fn following(code: &Table<Instruction>, tails: &Tails, here: u32) -> u32
    requires { (here < length code.now) × Cover tails.now (length code.now) }
    ensures { result ≡ entry_from (length code.now) tails.now (here + 1) }
{
    let next = code.after(here, 1);
    if next < code.len() {
        entry(&tails.from, next)
    } else {
        NONE
    }
}

#[inline(always)]
#[never_panics]
fn entry(table: &Table<u32>, index: u32) -> u32
    requires { index < length table.now }
    ensures { result ≡ entry_at table.now index }
{
    table.item(index)
}

#[never_panics]
fn rewrite(code: &mut Table<Instruction>, tails: &Tails)
    requires { Cover tails.now (length code.old) }
    ensures { IsRewritten tails.now code.old code.new (length code.old) }
{
    let mut here = 0;
    while here < code.len() {
        here = rewrite_row(code, tails, here);
    }
}

/// Gives the next position to look at.
#[inline(always)]
#[never_panics]
fn rewrite_row(code: &mut Table<Instruction>, tails: &Tails, here: u32) -> u32
    requires { (here < length code.old) × Cover tails.now (length code.old) }
    ensures onward { (here < result) × (result ≤ length code.new) }
    ensures rewrites {
        (first : List Instruction)
        → IsRewritten tails.now first code.old here
        → IsRewritten tails.now first code.new result
    }
{
    let (it, next) = (code.item(here), code.after(here, 1));
    let variable = following(code, tails, here);
    if !matches!(it.op, Op::Set) || variable >= CONSTANT || it.c != variable {
        return next;
    }
    let leaving = instruction(Op::Return, 0, it.a, 0, 0);
    if !matches!(code.item(next).op, Op::Exit) {
        code.put(here, leaving);
        return next;
    }
    code.put(here, marker(Op::Nothing, 0));
    code.put(next, leaving);
    code.after(next, 1)
}
