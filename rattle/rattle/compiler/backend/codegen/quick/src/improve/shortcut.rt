// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lets a jump go straight to where the next one leads.

ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed };
ghost {
  from Rattle.flat.specs.Passes.Shortening use
    GoesAhead, HasJump, IsPlaced, MayPut, OnlyNotes, Shortens
};
ghost { from Rattle.flat.specs.Unrolling use IsWhole };
ghost { from Rattle.flat.specs.View use IsCounted, program_of };
ghost { from Rattle.flat_ir.specs.Program use IsShaped, is_jump_to, is_label, op_at };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from Rattle.flat_rules.specs.Knowing use AreAvailable };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::{Builder, Target, UNAIMED};
use flat_ir::*;

/// It goes backward, so that a chain of jumps ends where its last one does.
pub fn shorten_all<level l>(b: &mut Builder)
where
    l >= 1,
    logic l
    requires shaped { IsShaped (program_of b.old) × IsCounted b.old × IsIndexed b.old }
    requires available { AreAvailable (program_of b.old) }
    ensures { Shortens b.old b.new }
{
    b.forget_links();
    let last = b.position() - 1;
    for back in 1..last {
        if is_jump(b.op(last - back)) {
            shorten(b, last - back);
        }
    }
}

fn shorten<level l>(b: &mut Builder, at: u32)
where
    l >= 1,
    logic l
    requires { HasJump b.old at }
    ensures { Shortens b.old b.new }
{
    if !goes_ahead(b, at) {
        return;
    }
    let (before, label, after) = (b.op(at - 1), b.op(at).c, b.op(at + 1));
    if is_branch(before) && is_label(after, before.c) {
        return turn(b, at);
    } else if is_label(after, after.c) && is_label(b.ops.item_if_any(at + 2, NOTHING), label) {
        return fall(b, at);
    } else if is_label(before, before.c) {
        return pass(b, at);
    }
}

#[inline(always)]
fn goes_ahead(b: &Builder, at: u32) -> bool
    requires { HasJump b.now at }
    ensures { IsTrue result → GoesAhead b.now at }
{
    let first = b.targets.item(b.op(at).c).first;
    is_no_loop(b.op(first.min(at)))
}

/// A branch over the jump alone becomes the opposite one.
fn turn<level l>(b: &mut Builder, at: u32)
where
    l >= 1,
    logic l
    requires { HasJump b.old at × GoesAhead b.old at }
    requires over {
        ((op_at (program_of b.old) (at - 1)).kind ≡ Kind.Branch)
        × (is_label (op_at (program_of b.old) (at - 1)).c (op_at (program_of b.old) (at + 1)) ≡ true)
    }
    ensures { Shortens b.old b.new }
{
    let (branch, c) = (b.op(at - 1), b.op(at).c);
    one_fewer(b, branch.c);
    aim_from(b, c, at - 1);
    let x = opposite(branch.x);
    put(b, at, at - 1, Op { c, x, ..branch }, true);
}

/// The jump goes over a label alone.
fn fall<level l>(b: &mut Builder, at: u32)
where
    l >= 1,
    logic l
    requires { HasJump b.old at }
    requires over {
        ((op_at (program_of b.old) (at + 1)).kind ≡ Kind.Label)
        × (is_label (op_at (program_of b.old) at).c (op_at (program_of b.old) (at + 2)) ≡ true)
    }
    ensures { Shortens b.old b.new }
{
    one_fewer(b, b.op(at).c);
    put(b, at, at, NOTHING, true);
}

/// The only way to the label before the jump goes past both.
fn pass<level l>(b: &mut Builder, at: u32)
where
    l >= 1,
    logic l
    requires { HasJump b.old at × GoesAhead b.old at }
    requires after { (op_at (program_of b.old) (at - 1)).kind ≡ Kind.Label }
    ensures { Shortens b.old b.new }
{
    let (label, c) = (b.op(at - 1).c, b.op(at).c);
    let own = b.targets.item(label);
    let from = own.first.min(at);
    let jump = b.op(from);
    let is_entered = super::prune::falls_through(b.op(at.saturating_sub(2)));
    if own.jumps != 1 || is_entered || !is_jump_to(jump, label) {
        return;
    }
    one_fewer(b, label);
    aim_from(b, c, from);
    put(b, at, from, Op { c, ..jump }, false);
}

fn put<level l>(b: &mut Builder, at: u32, from: u32, instead: Op, drops: bool)
where
    l >= 1,
    logic l
    requires { IsWhole b.old × ((at < length b.old.ops) × (from < length b.old.ops)) }
    requires may { MayPut b.old at from instead drops }
    ensures { Shortens b.old b.new }
{
    b.ops.put(from, instead);
    if drops {
        b.ops.put(at, NOTHING);
    }
}

#[inline(always)]
fn one_fewer(b: &mut Builder, label: Label)
    requires { IsWhole b.old × IsPlaced b.old label }
    ensures { OnlyNotes b.old b.new }
{
    let target = b.targets.item(label);
    let left = if target.jumps > 1 {
        Target {
            jumps: target.jumps - 1,
            ..target
        }
    } else {
        UNAIMED
    };
    b.targets.put(label, left);
}

#[inline(always)]
fn aim_from(b: &mut Builder, label: Label, from: u32)
    requires { IsWhole b.old × IsPlaced b.old label }
    ensures { OnlyNotes b.old b.new }
{
    let target = b.targets.item(label);
    let first = target.first.min(from);
    b.targets.put(label, Target { first, ..target });
}

#[inline(always)]
fn opposite(condition: u8) -> u8
    ensures { (result / 2 ≡ condition / 2) × ¬ (result % 2 ≡ condition % 2) }
{
    if condition % 2 == 0 {
        condition + 1
    } else {
        condition - 1
    }
}

#[inline(always)]
fn is_label(op: Op, label: Label) -> bool
    ensures { IsTrue result → is_label label op ≡ true }
{
    matches!(op.kind, Kind::Label) && op.c == label
}

#[inline(always)]
fn is_jump_to(op: Op, label: Label) -> bool
    ensures { IsTrue result → is_jump_to label op ≡ true }
{
    matches!(op.kind, Kind::Jump | Kind::Branch) && op.c == label
}

#[inline(always)]
fn is_jump(op: Op) -> bool
    ensures { IsTrue result → op.kind ≡ Kind.Jump }
{
    matches!(op.kind, Kind::Jump)
}

#[inline(always)]
fn is_branch(op: Op) -> bool
    ensures { IsTrue result → op.kind ≡ Kind.Branch }
{
    matches!(op.kind, Kind::Branch)
}

#[inline(always)]
fn is_no_loop(op: Op) -> bool
    ensures { IsTrue result → ¬ (op.kind ≡ Kind.Loop) }
{
    !matches!(op.kind, Kind::Loop)
}
