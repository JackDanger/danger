// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What decides a branch: the form of its first operand, or an earlier test of it.

ghost { from Rattle.flat.specs.Passes.Recalling use Forces, Gives };
ghost {
  from Rattle.flat.specs.Recalling use Clears, IsAtLeast, IsAtMost, IsBranch, IsLimit, Splits
};
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Operators use words_test };
ghost { from Rattle.flat_ir.specs.Program use kind_at };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleLemmas.Widths use Width };
ghost { from std.Option use some };

use crate::builder::Builder;
use crate::fold;
use flat_ir::*;

pub fn by_form(b: &Builder, position: u32) -> Option<bool>
    requires { IsBranch b.now position }
    ensures { IfSome result (Forces (program_of b.now) (λ _ _. Unit {0}) position) }
{
    let most = most(b, position)?;
    by_bound(b, position, most)
}

/// By a branch that `held` or didn't.
#[inline(always)]
pub fn by_test(b: &Builder, from: u32, held: bool, position: u32) -> Option<bool>
    requires { IsBranch b.now position × (from < length b.now.ops) }
    ensures {
        IfSome result λ holds.
          (kind_at (program_of b.now) from ≡ Kind.Branch)
          × Forces
              (program_of b.now)
              (λ placement now. Gives (program_of b.now) placement now from held)
              position holds
    }
{
    let (known, test) = (b.op(from), b.op(position));
    if !is_branch(known.kind) || known.a != test.a || known.width != test.width {
        return None;
    }
    if known.b == test.b && known.x / 2 == test.x / 2 {
        return Some(agrees(held, known.x, test.x));
    } else if !was_below(held, known.x) {
        let least = least(b, from, held)?;
        return by_floor(b, position, least);
    }
    let above = limit(b, from);
    if above == 0 {
        return None;
    }
    by_bound(b, position, above - 1)
}

#[inline(always)]
pub fn is_branch(kind: Kind) -> bool
    ensures { IsTrue result → kind ≡ Kind.Branch }
{
    matches!(kind, Kind::Branch)
}

/// Of two conditions on one flag.
#[inline(always)]
fn agrees(held: bool, first: u8, second: u8) -> bool
    ensures {
        result ≡ cond held (eqb (first % 2) (second % 2)) (not (eqb (first % 2) (second % 2)))
    }
{
    held == (first % 2 == second % 2)
}

#[inline(always)]
fn was_below(held: bool, condition: u8) -> bool
    ensures { IsTrue result → condition ≡ cond held 2 3 }
{
    condition == if held { BELOW } else { ABOVE_OR_EQUAL }
}

/// No less than the second operand.
fn limit(b: &Builder, position: u32) -> u64
    requires { IsBranch b.now position }
    ensures { IsLimit (program_of b.now) position result }
{
    let test = b.op(position);
    match fold::bits(b, test.b) {
        Some(bits) if test.b != ANY => bits.min(mask(test.width)),
        _ => mask(test.width),
    }
}

/// No more than the first operand of a branch that `held` or didn't.
fn least(b: &Builder, position: u32, held: bool) -> Option<u64>
    requires { IsBranch b.now position }
    ensures { IfSome result (IsAtLeast (program_of b.now) position held) }
{
    let test = b.op(position);
    let key = fold::bits(b, test.b)?;
    if test.b == ANY || key >= mask(test.width) || b.at(test.a).class > 8 {
        return None;
    }
    floor(test.x, held, key)
}

#[inline(always)]
fn floor(condition: u8, held: bool, key: u64) -> Option<u64>
    requires { key < 2 ^ 64 - 1 }
    ensures {
        IfSome result
          λ least. (w : Width) (n : ℕ) → words_test condition w n key ≡ some held → least ≤ n
    }
{
    match condition {
        BELOW if !held => Some(key),
        ABOVE_OR_EQUAL if held => Some(key),
        BELOW_OR_EQUAL if !held => Some(key + 1),
        ABOVE if held => Some(key + 1),
        EQUAL if !held && key == 0 => Some(1),
        NOT_EQUAL if held && key == 0 => Some(1),
        _ => None,
    }
}

/// No less than the first operand.
#[inline(always)]
fn most(b: &Builder, position: u32) -> Option<u64>
    requires { IsBranch b.now position }
    ensures { IfSome result (IsAtMost (program_of b.now) position) }
{
    let test = b.op(position);
    let op = b.at(test.a);
    match op.kind {
        Kind::Alu if op.x == AND && op.b != ANY => fold::bits(b, op.b),
        _ if is_computed(op.kind) && op.class < test.width => Some(mask(op.class)),
        _ => None,
    }
}

#[inline(always)]
fn is_computed(kind: Kind) -> bool
    ensures { IsTrue result → ¬ (kind ≡ Kind.Constant) × ¬ (kind ≡ Kind.Frame) }
{
    !matches!(kind, Kind::Constant | Kind::Frame)
}

/// What the test gives if its first operand is at most this.
fn by_bound(b: &Builder, position: u32, most: u64) -> Option<bool>
    requires { IsBranch b.now position }
    ensures { IfSome result (Splits (program_of b.now) position most) }
{
    let test = b.op(position);
    let key = fold::bits(b, test.b)?;
    if test.b == ANY || key > mask(test.width) || b.at(test.a).class > 8 {
        return None;
    }
    splits(test.x, most, key)
}

#[inline(always)]
fn splits(condition: u8, most: u64, key: u64) -> Option<bool>
    ensures {
        IfSome result
          λ holds. (w : Width) (n : ℕ) → n ≤ most → words_test condition w n key ≡ some holds
    }
{
    match condition {
        BELOW if most < key => Some(true),
        ABOVE_OR_EQUAL if most < key => Some(false),
        BELOW_OR_EQUAL if most <= key => Some(true),
        ABOVE if most <= key => Some(false),
        _ => None,
    }
}

/// What the test gives if its first operand is at least this.
fn by_floor(b: &Builder, position: u32, least: u64) -> Option<bool>
    requires { IsBranch b.now position }
    ensures { IfSome result (Clears (program_of b.now) position least) }
{
    let test = b.op(position);
    let key = fold::bits(b, test.b)?;
    if test.b == ANY || key > mask(test.width) || b.at(test.a).class > 8 {
        return None;
    }
    clears(test.x, least, key)
}

#[inline(always)]
fn clears(condition: u8, least: u64, key: u64) -> Option<bool>
    ensures {
        IfSome result
          λ holds. (w : Width) (n : ℕ) → least ≤ n → words_test condition w n key ≡ some holds
    }
{
    match condition {
        BELOW if key <= least => Some(false),
        ABOVE_OR_EQUAL if key <= least => Some(true),
        BELOW_OR_EQUAL if key < least => Some(false),
        ABOVE if key < least => Some(true),
        EQUAL if key < least => Some(false),
        NOT_EQUAL if key < least => Some(true),
        _ => None,
    }
}
