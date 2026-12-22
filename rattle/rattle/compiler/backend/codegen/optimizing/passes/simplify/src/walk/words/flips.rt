// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rules for flipping bits: a complement, an exclusive or with a constant, and a subtraction from a
//! run of ones. A cast between signed and unsigned is written with these, and comes to no code.

ghost { from Rattle.mid.types use BinOp, Operand };
ghost { from Rattle.simplify.specs.Rules.Opposites use OppositeOf };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Reading use FlipIs, MaskedFlip, OnlyFlips, Unextended };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Holding, Live, Readable as Readable_, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.walk_rules.specs.Lemmas.Arith use P };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::{eval, known};
use crate::walk::arith::{plain, set, zext};
use crate::walk::state::{Dest, Walk, in_reg};
use crate::walk::tables::value_table::Expr;
use crate::walk::tables::values::{Values, def};
use machine::{Size, Width};
use mid::{BinOp, Func, Inst, Operand, Test, UnOp};
use mid_func::operand::{imm, reg};
use support::word;

/// The value is the low bits of `from` at size `s`, with the bits of `mask` flipped.
#[derive(Drop)]
pub enum Flip {
    Of { s: Size, from: Operand, mask: u64 },
    None,
}

pub fn flip_of(out: &Func, v: &Values, a: Operand) -> Flip
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { FlipIs out.now v.now a result }
{
    match def(out, v, a) {
        Inst::Un {
            op: UnOp::Not,
            s,
            src,
            ..
        } => Flip::Of {
            s,
            from: reg(src),
            mask: word::mask(word::width_of(s)),
        },
        Inst::Bin {
            op: BinOp::Xor,
            s,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } => Flip::Of {
            s,
            from: lhs,
            mask: word::low(word::width_of(s), bits),
        },
        _ => Flip::None,
    }
}

/// Writes the flip: just the value for a mask of no bits, and a complement for a mask of all.
fn emit(w: &mut Walk, dest: Dest, s: Size, a: Operand, mask: u64) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (mask < P s) }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (On s BinOp.Xor a (Operand.Imm mask))) result
    }
{
    let width = word::width_of(s);
    if mask == 0 {
        return zext(w, dest, width, a);
    }
    if mask == word::mask(width) {
        let src = in_reg(w, Dest::Fresh, a);
        let k = known::un(UnOp::Not, s, w.t.values.known_of(reg(src)));
        return w.value(
            dest,
            Expr::Un {
                op: UnOp::Not,
                s,
                src,
            },
            k,
        );
    }
    plain(w, dest, BinOp::Xor, s, a, imm(mask))
}

/// The operand under a flip of every bit of `mask`, where `a` keeps just those bits of that flip.
/// A flip at 32 bits says nothing of a mask at 64.
fn masked_flip(out: &Func, v: &Values, s: Size, a: Operand, mask: u64) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now a × (mask < P s) }
    ensures { MaskedFlip out.now v.now s a mask result }
{
    if let Inst::Bin {
        op: BinOp::And,
        s: size,
        lhs,
        rhs: Operand::Imm { bits },
        ..
    } = def(out, v, a)
    {
        if let Flip::Of {
            s: inner,
            from,
            mask: first,
        } = flip_of(out, v, lhs)
        {
            if size == s && bits == mask && first & mask == mask {
                if inner == s || s == Size::S32 {
                    return Some(from);
                }
            }
        }
    }
    None
}

/// The value of `a` at size `s` with the bits of `mask` flipped. A flip that made `a`, or that `a`
/// extends, joins this one.
fn flipped_at(w: &mut Walk, dest: Dest, s: Size, a: Operand, mask: u64) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (mask < P s) }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (On s BinOp.Xor a (Operand.Imm mask))) result
    }
{
    if let Flip::Of {
        s: inner,
        from,
        mask: first,
    } = flip_of(w.out, &w.t.values, a)
    {
        if inner == s || s == Size::S32 {
            return emit(w, dest, s, from, word::low(word::width_of(s), first ^ mask));
        }
    }
    if let Some(from) = masked_flip(w.out, &w.t.values, s, a, mask) {
        return plain(w, dest, BinOp::And, s, from, imm(mask));
    }
    if let Inst::Zext {
        from: width,
        src,
        ..
    } = def(w.out, &w.t.values, a)
    {
        if let Flip::Of {
            from,
            mask: first,
            ..
        } = flip_of(w.out, &w.t.values, reg(src))
        {
            if width != Width::W64 && mask == word::low(width, first) {
                return zext(w, dest, width, from);
            }
        }
    }
    emit(w, dest, s, a, mask)
}

/// The test that fails where the one that set the flag `a` holds.
fn opposite_of(out: &Func, v: &Values, a: Operand) -> Option<Test>
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { OppositeOf out.now v.now a result }
{
    let Inst::Set {
        test: Test::Int { cond, w, lhs, rhs },
        ..
    } = def(out, v, a)
    else {
        return None;
    };
    let cond = eval::negated(cond);
    Some(Test::Int { cond, w, lhs, rhs })
}

/// Whether the test asks about what a join or a select picks. Its flag may come to several lines,
/// which the opposite flag would repeat.
fn asks_choice(out: &Func, v: &Values, test: Test) -> bool
    requires { Readable_ out.now v.now × LiveTest out.now test }
{
    let Test::Int { lhs, .. } = test else {
        return false;
    };
    match def(out, v, lhs) {
        Inst::Move { .. } | Inst::Select { .. } => true,
        _ => false,
    }
}

/// The value of `a ^ mask`, which for a flag and 1 is the flag of the opposite test.
pub fn xor(w: &mut Walk, dest: Dest, s: Size, a: Operand, mask: u64) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (mask < P s) }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (On s BinOp.Xor a (Operand.Imm mask))) result
    }
{
    if mask == 1 {
        if let Some(test) = opposite_of(w.out, &w.t.values, a) {
            if !asks_choice(w.out, &w.t.values, test) {
                return set(w, dest, test);
            }
        }
    }
    flipped(w, dest, s, a, mask)
}

/// The value of `a` at `size` with the bits of `mask` flipped.
pub fn flipped(w: &mut Walk, dest: Dest, size: Size, a: Operand, mask: u64) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (mask < P size) }
    ensures {
        Valued w.old w.new dest
          (Holding a)
          (word_of (On size BinOp.Xor a (Operand.Imm mask)))
          result
    }
{
    let is_half = mask <= 0xffff_ffff && w.t.values.known_of(a).fits(Width::W32);
    let s = if is_half { Size::S32 } else { size };
    flipped_at(w, dest, s, a, mask)
}

/// Whether taking `b` from `ones` borrows nowhere.
pub fn only_flips(out: &Func, v: &Values, s: Size, ones: u64, b: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now b × (ones < P s) }
    ensures { T result → OnlyFlips out.now v.now s ones b }
{
    let may_be_set = !known::low(word::width_of(s), v.known_of(b)).zeros;
    word::low(word::width_of(s), may_be_set) & !ones == 0
}

/// The operand without a flip that leaves its low bits as they are.
pub fn unflipped(out: &Func, v: &Values, width: Width, a: Operand) -> Operand
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { Unextended out.now v.now width a result }
{
    match flip_of(out, v, a) {
        Flip::Of { from, mask, .. } if width != Width::W64 && word::low(width, mask) == 0 => from,
        _ => a,
    }
}
