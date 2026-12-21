// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Or` of two words under one mask takes the mask once, as in a search that tests eight bytes
//! in each word. An `And` or an `Or` takes an operand once.

ghost {
  from Rattle.simplify.specs.Rules.Common use
    Joined as Joined_, MissingIs, Repeated, ShortFlip, Taken, WithIs
};
ghost { from Rattle.simplify.specs.Rules.Matching use Bitwise };
ghost { from Rattle.simplify.specs.Variants use a_binop_or };
ghost { from Rattle.simplify.specs.Walk.Told use Aimed, Live, WalkOk, out_of, values_of };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::arith::plain;
use crate::walk::deciding::cheaper::is_local;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::values::{def, resolved};
use crate::walk::words::flips::{Flip, flip_of, flipped};
use machine::Size;
use mid::{BinOp, Inst, Operand};
use mid_func::operand::{imm, same};
use support::word;

/// An operation on a word and a number.
#[derive(Clone, Copy)]
pub struct With {
    from: Operand,
    bits: u64,
}

/// The word and the number of which `op` makes `a` in this block. A line of another block would
/// stay, so a rule would save nothing by it.
fn with_number(w: &Walk, op: BinOp, s: Size, a: Operand) -> Option<With>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { WithIs (out_of w.now) (values_of w.now) op s a result }
{
    let Inst::Bin {
        op: own,
        s: size,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, a)
    else {
        return None;
    };
    let Operand::Imm { bits } = resolved(w.out, &w.t.values, rhs) else {
        return None;
    };
    if own != op || size != s || !is_local(&w.t.values, w.block, a) {
        return None;
    }
    Some(With { from: lhs, bits })
}

/// `x & m | y & m` is `(x | y) & m`.
fn of_masked(w: &mut Walk, dest: Dest, s: Size, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Joined_ w.old w.new dest a_binop_or s a b result }
{
    let x = with_number(w, BinOp::And, s, a)?;
    let y = with_number(w, BinOp::And, s, b)?;
    if x.bits != y.bits {
        return None;
    }
    let either = plain(w, Dest::Fresh, BinOp::Or, s, x.from, y.from);
    Some(plain(w, dest, BinOp::And, s, either, imm(x.bits)))
}

/// `a` is `x & m ^ m`, the bits of the mask that `x` lacks.
fn missing(w: &Walk, s: Size, a: Operand) -> Option<With>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { MissingIs (out_of w.now) (values_of w.now) s a result }
{
    let flip = with_number(w, BinOp::Xor, s, a)?;
    let kept = with_number(w, BinOp::And, s, flip.from)?;
    if flip.bits != kept.bits {
        return None;
    }
    Some(kept)
}

/// A bit that either word lacks is one that their `And` lacks.
fn of_missing(w: &mut Walk, dest: Dest, s: Size, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Joined_ w.old w.new dest a_binop_or s a b result }
{
    let x = missing(w, s, a)?;
    let y = missing(w, s, b)?;
    if x.bits != y.bits {
        return None;
    }
    let both = plain(w, Dest::Fresh, BinOp::And, s, x.from, y.from);
    let kept = plain(w, Dest::Fresh, BinOp::And, s, both, imm(x.bits));
    Some(plain(w, dest, BinOp::Xor, s, kept, imm(x.bits)))
}

/// The word and the bits of it that `a` flips in this block, where both lie below bit `end`.
fn short_flip(w: &Walk, a: Operand, end: u64) -> Option<With>
    requires { WalkOk w.now × Live (out_of w.now) a × (end ≤ 32) }
    ensures { ShortFlip (out_of w.now) (values_of w.now) end a result }
{
    let Flip::Of { from, mask, .. } = flip_of(w.out, &w.t.values, a) else {
        return None;
    };
    let above = 1u64 << end;
    if mask < above && w.t.values.known_of(from).hi < above && is_local(&w.t.values, w.block, a) {
        Some(With { from, bits: mask })
    } else {
        None
    }
}

/// Where `b` is shifted past all of `a`, their flips become one flip of the joined word.
fn of_flips(w: &mut Walk, dest: Dest, s: Size, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Joined_ w.old w.new dest a_binop_or s a b result }
{
    let moved = with_number(w, BinOp::Shl, s, b)?;
    let width = word::width_of(s);
    if moved.bits > 32 || moved.bits >= word::bits(width) as u64 {
        return None;
    }
    let x = short_flip(w, a, moved.bits)?;
    let y = short_flip(w, moved.from, 32)?;
    let raised = plain(w, Dest::Fresh, BinOp::Shl, s, y.from, imm(moved.bits));
    let both = plain(w, Dest::Fresh, BinOp::Or, s, x.from, raised);
    let mask = word::low(width, x.bits | (y.bits << moved.bits));
    Some(flipped(w, dest, s, both, mask))
}

/// Whether `op` of `part` and another operand made `whole`.
fn has_taken(w: &Walk, op: BinOp, s: Size, whole: Operand, part: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) whole × Bitwise op }
    ensures { T result → Taken (out_of w.now) (values_of w.now) op s whole part }
{
    match def(w.out, &w.t.values, whole) {
        Inst::Bin {
            op: own,
            s: size,
            lhs,
            rhs,
            ..
        } => own == op && size == s && (same(lhs, part) || same(rhs, part)),
        _ => false,
    }
}

/// The operand that `a op b` is, at the size, for an `And` or an `Or` that adds nothing to it.
pub fn repeated(w: &Walk, op: BinOp, s: Size, a: Operand, b: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) b × Bitwise op }
    ensures { Repeated (out_of w.now) (values_of w.now) op s a b result }
{
    if same(a, b) || has_taken(w, op, s, a, b) {
        Some(a)
    } else if has_taken(w, op, s, b, a) {
        Some(b)
    } else {
        None
    }
}

pub fn or_of(
    w: &mut Walk,
    dest: Dest,
    op: BinOp,
    s: Size,
    a: Operand,
    b: Operand,
) -> Option<Operand>
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Joined_ w.old w.new dest op s a b result }
{
    if op != BinOp::Or {
        return None;
    }
    if let Some(value) = of_masked(w, dest, s, a, b) {
        return Some(value);
    }
    if let Some(value) = of_missing(w, dest, s, a, b) {
        return Some(value);
    }
    of_flips(w, dest, s, a, b)
}
