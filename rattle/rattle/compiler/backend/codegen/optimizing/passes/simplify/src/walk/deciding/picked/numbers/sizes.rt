// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The greatest or the least size of some floats. With no sign they stand in the order of their
//! words, so the choice is one of words, which lanes make.

ghost { from Rattle.mid.types use Operand, Test-Type as Test };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use HeldIn, Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Blends use Blended, PicksAs };
ghost {
  from Rattle.simplify.specs.Walk.Told.Sizes use Grows, Shrinks, held_in, infinite, order_of, signed
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Options use IfSome };

use crate::values::known;
use crate::walk::deciding::picked::numbers::Choice;
use crate::walk::deciding::picked::pick;
use crate::walk::lanes::moved;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::resolved;
use ids::Class;
use machine::{Float, Width};
use mid::{BLOCKS, Cond, FloatCond, Inst, Operand, Reg, Test};
use mid_func::operand::{imm, reg, same};

pub fn infinite(f: Float) -> u64
    ensures { result ≡ infinite f }
{
    match f {
        Float::F32 => 0x7f80_0000,
        Float::F64 => 0x7ff0_0000_0000_0000,
    }
}

/// The least word with a sign.
pub fn signed(f: Float) -> u64
    ensures { result ≡ signed f }
{
    match f {
        Float::F32 => 1 << 31,
        Float::F64 => 1 << 63,
    }
}

/// Whether the select takes `yes`, which has no sign, where it is above `no`, which is no NaN.
fn grows(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Float>
    requires { WalkOk w.now × Live (out_of w.now) yes × Live (out_of w.now) no }
    ensures { IfSome result (λ f. Grows w.now f test yes no) }
{
    let Test::Float { cond, f, lhs, rhs } = test else {
        return None;
    };
    if !same(no, reg(lhs)) || !same(yes, reg(rhs)) {
        return None;
    }
    let (kept, size) = (w.t.values.known_of(no), w.t.values.known_of(yes));
    if kept.hi > infinite(f) || size.hi >= signed(f) {
        return None;
    }
    match cond {
        FloatCond::Lt => Some(f),
        FloatCond::Le => Some(f),
        _ => None,
    }
}

/// The same, where it is below.
fn shrinks(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Float>
    requires { WalkOk w.now × Live (out_of w.now) yes × Live (out_of w.now) no }
    ensures { IfSome result (λ f. Shrinks w.now f test yes no) }
{
    let Test::Float { cond, f, lhs, rhs } = test else {
        return None;
    };
    if !same(yes, reg(lhs)) || !same(no, reg(rhs)) {
        return None;
    }
    let (kept, size) = (w.t.values.known_of(no), w.t.values.known_of(yes));
    if kept.hi > infinite(f) || size.hi >= signed(f) {
        return None;
    }
    match cond {
        FloatCond::Lt => Some(f),
        FloatCond::Le => Some(f),
        _ => None,
    }
}

/// Whether the block is in a loop that `vector` may still take.
fn may_widen(w: &Walk) -> bool {
    w.stage == Stage::Early && w.analyses.loops.depth[w.block.id as usize % BLOCKS] > 0
}

/// A general register that holds the word of `src`.
fn in_general(w: &mut Walk, src: Operand) -> Reg
    requires { WalkOk w.old × Live (out_of w.old) src }
    ensures { HeldIn w.old w.new Dest.Fresh src (Operand.Reg result) }
{
    let word = resolved(w.out, &w.t.values, src);
    let class = Class::Int;
    let key = Key::Moved { class, src: word };
    if let Some(Operand::Reg { reg: found }) = w.t.table.find(&w.analyses.dom, &key, w.block) {
        return found;
    }
    let k = w.t.values.known_of(word);
    let dst = w.target(Dest::Fresh);
    w.define(Inst::Move { dst, src: word }, dst, k);
    w.remember(key, reg(dst));
    dst
}

fn held_in(f: Float) -> Width
    ensures { result ≡ held_in f }
{
    match f {
        Float::F32 => Width::W32,
        Float::F64 => Width::W64,
    }
}

/// Lanes of words compare by sign alone.
fn order_of(f: Float) -> Cond
    ensures { result ≡ order_of f }
{
    match f {
        Float::F32 => Cond::Ugt,
        Float::F64 => Cond::Sgt,
    }
}

fn above(f: Float, lhs: Operand, rhs: Operand) -> Test
    ensures { result ≡ Test.Int (order_of f) (held_in f) lhs rhs }
{
    let (cond, w) = (order_of(f), held_in(f));
    Test::Int { cond, w, lhs, rhs }
}

/// The select on words.
pub fn greater(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Blended w.old w.new dst test yes no result }
{
    if !may_widen(w) {
        return None;
    }
    let f = grows(w, test, yes, no)?;
    let top = infinite(f);
    let size = reg(in_general(w, yes));
    let kept = reg(in_general(w, no));
    let number = pick(w, above(f, size, imm(top)), imm(0), size);
    let most = pick(w, above(f, number, kept), number, kept);
    let value = reg(moved(w, Dest::Reg { reg: dst }, most));
    w.narrow(value, known::range(0, top));
    Some(value)
}

/// The same for the lesser, which a NaN's word never is.
pub fn lesser(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Blended w.old w.new dst test yes no result }
{
    if !may_widen(w) {
        return None;
    }
    let f = shrinks(w, test, yes, no)?;
    let top = infinite(f);
    let size = reg(in_general(w, yes));
    let kept = reg(in_general(w, no));
    let least = pick(w, above(f, kept, size), size, kept);
    let value = reg(moved(w, Dest::Reg { reg: dst }, least));
    w.narrow(value, known::range(0, top));
    Some(value)
}

/// A select on words of such `f64` by a signed test, which lanes of words have.
pub fn by_sign(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Choice>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { PicksAs w.now test yes no result }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    else {
        return None;
    };
    let Cond::Ugt = cond else {
        return None;
    };
    let (a, b) = (w.t.values.known_of(lhs), w.t.values.known_of(rhs));
    if !may_widen(w) || a.hi.min(b.hi) != infinite(Float::F64) {
        return None;
    }
    let Cond::Ugt = known::unsigned_if_positive(Cond::Sgt, width, a, b) else {
        return None;
    };
    let test = Test::Int {
        cond: Cond::Sgt,
        w: width,
        lhs,
        rhs,
    };
    Some(Choice { test, yes, no })
}
