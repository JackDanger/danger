// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An operation on the bits of a float, as `abs` and `copysign` are, done in the vector register
//! that holds the float.

ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.simplify.specs.Walk.Told use HeldIn, Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Bits use
    Bitwise, FlippedBy, IsWhole, Joined, MaskedBy, OnBits
};
ghost { from Rattle.simplify.specs.Walk.Told.Sides use LineOf };
ghost { from Rattle.simplify.specs.Walk.Told.Units use Defined, Moved as Moved_ };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known;
use crate::walk::bytes::shuffled;
use crate::walk::lanes::floats::relaned::of_half;
use crate::walk::lanes::floats::singles::sign_bit;
use crate::walk::lanes::picks::before_move;
use crate::walk::lanes::{Line, from_lanes, moved, numbered};
use crate::walk::state::{Dest, Stage, Walk, in_reg};
use crate::walk::tables::value_table::{Change, Expr, Key};
use crate::walk::tables::values::{class, def, resolved};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Inst, LaneOp, Operand, Reg};
use mid_func::lanes::has;
use mid_func::operand::{imm, is_imm, reg, same};
use support::word;

/// `op` of a word and a number.
#[derive(Clone, Copy)]
pub struct Masked {
    pub op: BinOp,
    pub of: Reg,
    pub bits: u64,
}

/// The word of `of`, with `bit` flipped.
#[derive(Clone, Copy)]
pub struct Flipped {
    pub of: Reg,
    pub bit: u64,
}

/// The number with which the operation on whole words gives what it gives at this size.
fn on_bits(op: BinOp, s: Size, bits: u64) -> Option<u64>
    ensures { OnBits op s bits result }
{
    match (op, s) {
        (BinOp::And, Size::S32) => Some(word::low(Width::W32, bits)),
        (BinOp::And, Size::S64) => Some(bits),
        (BinOp::Or, Size::S64) => Some(bits),
        (BinOp::Xor, Size::S64) => Some(bits),
        _ => None,
    }
}

/// The operation on a float's bits that wrote the word.
fn masked_by(w: &Walk, word: Operand) -> Option<Masked>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { MaskedBy w.now word result }
{
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, word)
    else {
        return None;
    };
    let Operand::Reg { reg: held } = lhs else {
        return None;
    };
    let Operand::Imm { bits: number } = resolved(w.out, &w.t.values, rhs) else {
        return None;
    };
    let bits = on_bits(op, s, number)?;
    let of = before_move(w, held, Class::Int);
    if class(w.out, of) != Class::Float || !has(&w.t.lanes, LaneOp::Each { op }, Width::W64) {
        return None;
    }
    Some(Masked { op, of, bits })
}

/// A general register that holds the word of the float.
fn general_of(w: &Walk, float: Reg) -> Option<Reg>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg float) }
    ensures { IfSome result (Moved_ w.now float) }
{
    let from = before_move(w, float, Class::Float);
    if class(w.out, from) == Class::Int {
        return Some(from);
    }
    let key = Key::Moved {
        class: Class::Int,
        src: reg(float),
    };
    match w.t.table.find(&w.analyses.dom, &key, w.block) {
        Some(Operand::Reg { reg: found }) => Some(found),
        _ => None,
    }
}

/// The word as a general register's with one bit flipped, if it is a negated float.
fn flipped_by(w: &Walk, word: Operand) -> Option<Flipped>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { IfSome result (FlippedBy w.now word) }
{
    let Operand::Reg { reg: held } = word else {
        return None;
    };
    let Inst::FloatNeg { f, src, .. } = def(w.out, &w.t.values, word) else {
        return None;
    };
    let expr = Expr::Changed {
        by: Change::Negate { f },
        src,
    };
    let found = w
        .t
        .table
        .find(&w.analyses.dom, &Key::Pure { expr }, w.block)?;
    if !same(found, reg(held)) {
        return None;
    }
    let of = general_of(w, src)?;
    Some(Flipped {
        of,
        bit: sign_bit(f),
    })
}

/// A general register that holds the word of `src`, which a vector register holds.
fn to_general(w: &mut Walk, dst: Reg, src: Operand) -> Reg
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × Live (out_of w.old) src }
    ensures { HeldIn w.old w.new (Dest.Reg dst) src (Operand.Reg result) }
{
    let Some(found) = flipped_by(w, src) else {
        return moved(w, Dest::Reg { reg: dst }, src);
    };
    let expr = Expr::Bin {
        op: BinOp::Xor,
        s: Size::S64,
        lhs: reg(found.of),
        rhs: imm(found.bit),
    };
    let value = w.value(Dest::Fresh, expr, known::ANY);
    in_reg(w, Dest::Reg { reg: dst }, value)
}

/// A vector register that holds the word, by a line if it is a float's bits under a mask.
fn in_lanes(w: &mut Walk, word: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { HeldIn w.old w.new Dest.Fresh word result }
{
    let Some(found) = masked_by(w, word) else {
        return reg(moved(w, Dest::Fresh, word));
    };
    let mask = moved(w, Dest::Fresh, imm(found.bits));
    let line = Line {
        op: LaneOp::Each { op: found.op },
        w: Width::W64,
        lhs: reg(found.of),
        rhs: reg(mask),
    };
    numbered(w, Dest::Fresh, line)
}

/// Whether `in_lanes` needs no move from a general register.
pub fn is_of_float(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
{
    from_lanes(w, word).is_some() || masked_by(w, word).is_some() || of_half(w, word).is_some()
}

/// An or with other bits may join parts to a word, which the rules for loads and halves take whole.
fn are_of_floats(w: &Walk, op: BinOp, lhs: Operand, rhs: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) lhs × Live (out_of w.now) rhs }
{
    let (left, right) = (is_of_float(w, lhs), is_of_float(w, rhs));
    let suits = match op {
        BinOp::Or => left && (right || is_imm(rhs)),
        _ => left || right,
    };
    suits && has(&w.t.lanes, LaneOp::Each { op }, Width::W64)
}

fn is_bitwise(op: BinOp) -> bool
    ensures { T result → Bitwise op }
{
    match op {
        BinOp::And => true,
        BinOp::Or => true,
        BinOp::Xor => true,
        _ => false,
    }
}

/// Whether an operation of this size reads all of the word.
fn is_whole(w: &Walk, s: Size, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → IsWhole w.now s a }
{
    match s {
        Size::S32 => w.t.values.known_of(a).fits(Width::W32),
        Size::S64 => true,
    }
}

/// The operation on the bits of two words that wrote the word, if one is of a float, as in
/// `copysign`.
fn joined_by(w: &Walk, word: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { Defined w.now word result }
{
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, word)
    else {
        return None;
    };
    if !is_bitwise(op) {
        return None;
    }
    if !is_whole(w, s, lhs) {
        return None;
    }
    if !is_whole(w, s, rhs) {
        return None;
    }
    if !are_of_floats(w, op, lhs, rhs) {
        return None;
    }
    Some(Line {
        op: LaneOp::Each { op },
        w: Width::W64,
        lhs,
        rhs,
    })
}

/// The line, on vector registers that hold the words of its operands.
pub fn relaned(w: &mut Walk, line: Line) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { LineOf w.old w.new Dest.Fresh line result }
{
    let lhs = in_lanes(w, line.lhs);
    let rhs = in_lanes(w, line.rhs);
    numbered(w, Dest::Fresh, Line { lhs, rhs, ..line })
}

/// As `in_lanes`, and such an operation is a line too.
fn joined(w: &mut Walk, word: Operand) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { Joined w.old w.new word result }
{
    if masked_by(w, word).is_some() {
        return Some(in_lanes(w, word));
    }
    let line = joined_by(w, word)?;
    Some(relaned(w, line))
}

/// A register of the class of `dst` that holds the word of `src`, which is of another class. Only
/// the last walk works on lanes, since `vector` takes no loop with such a line.
pub fn brought(w: &mut Walk, dst: Reg, src: Operand) -> Reg
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × Live (out_of w.old) src }
    ensures { HeldIn w.old w.new (Dest.Reg dst) src (Operand.Reg result) }
{
    if class(w.out, dst) == Class::Int {
        return to_general(w, dst, src);
    }
    let word = shuffled::of(w, dst, src);
    to_vector(w, dst, word)
}

fn to_vector(w: &mut Walk, dst: Reg, src: Operand) -> Reg
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × Live (out_of w.old) src }
    ensures { HeldIn w.old w.new (Dest.Reg dst) src (Operand.Reg result) }
{
    if let Operand::Reg { reg: held } = src {
        if class(w.out, held) == class(w.out, dst) {
            return in_reg(w, Dest::Reg { reg: dst }, src);
        }
    }
    if w.stage != Stage::Last || class(w.out, dst) != Class::Float {
        return moved(w, Dest::Reg { reg: dst }, src);
    }
    match joined(w, src) {
        Some(value) => in_reg(w, Dest::Reg { reg: dst }, value),
        None => moved(w, Dest::Reg { reg: dst }, src),
    }
}
