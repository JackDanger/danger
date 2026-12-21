// Copyright 2016 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.
// Modified by Anthropic, 2026-12-14

//! Tests of whether a number divides a value, with a product in place of the remainder.

ghost { from Rattle.mid.types use BinOp, Operand };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost { from Rattle.simplify.specs.Walk.Conditions.Cheaper use Made };
ghost { from Rattle.simplify.specs.Walk.Conditions.Multiples use AsksRest, Undoes, under_quotient };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, out_of };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::arith;
use crate::walk::deciding::cheaper::{is_local, is_made};
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::{Values, def, resolved};
use ids::Label;
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Cond, DivOp, Func, INSTS, Inst, Operand, Term, Test};
use mid_func::operand::{imm, reg, same};
use support::word;

/// A test of whether `by` divides `a`, or with `is_not` the opposite.
#[derive(Clone, Copy)]
struct Asked {
    s: Size,
    a: Operand,
    by: u64,
    is_not: bool,
}

/// A divisor as an odd number and a power of two, and what undoes a product by the odd number.
#[derive(Clone, Copy)]
struct Parts {
    odd: u64,
    twos: u64,
    undo: u64,
}

fn parts_of(s: Size, by: u64) -> Parts {
    let twos = u64::trailing_zeros(by) as u64 % 64;
    let odd = by >> twos;
    // Each step doubles the low bits that are right.
    let mut undo = odd;
    for counter in 0..5 {
        undo = undo.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(undo)));
    }
    let undo = word::low(word::width_of(s), undo);
    Parts { odd, twos, undo }
}

fn undoes(s: Size, by: u64, p: Parts) -> bool
    ensures { T result → Undoes s by p }
{
    let width = word::width_of(s);
    if p.twos >= word::bits(width) as u64 {
        return false;
    }
    let Some(whole) = p.odd.checked_mul(1 << p.twos) else {
        return false;
    };
    whole == by && word::low(width, p.odd.wrapping_mul(p.undo)) == 1
}

/// Whether a turn of `a` by `n` bits wrote `x`.
fn is_turned(out: &Func, v: &Values, x: Operand, s: Size, a: Operand, n: u64) -> bool
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { T result → Made out.now v.now x BinOp.Rol s a (Operand.Imm n) }
{
    match def(out, v, x) {
        Inst::Bin {
            op: BinOp::Rol,
            s: size,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } if size == s && bits == n => same(resolved(out, v, lhs), a),
        _ => false,
    }
}

fn at_most_quotient(asked: Asked, lhs: Operand) -> Test
    requires { 0 < asked.by }
    ensures { result ≡ under_quotient asked lhs }
{
    let w = word::width_of(asked.s);
    Test::Int {
        cond: if asked.is_not { Cond::Ugt } else { Cond::Ule },
        w,
        lhs,
        rhs: imm(word::mask(w) / asked.by),
    }
}

/// The product takes each multiple of an odd number to its quotient, and so the others above.
fn by_odd(w: &mut Walk, test: Test, asked: Asked, p: Parts) -> Test
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × AsksRest w.old test asked
        × Undoes asked.s asked.by p
        × (p.twos ≡ 0)
    }
    ensures { KeptTest w.old w.new test result }
{
    let (s, a, undo) = (asked.s, asked.a, imm(p.undo));
    let product = arith::bin(w, Dest::Fresh, BinOp::Mul, s, a, undo);
    if !is_made(w.out, &w.t.values, product, BinOp::Mul, s, a, undo) {
        return test;
    }
    at_most_quotient(asked, product)
}

/// The turn takes the bits that have to be 0 to the top.
fn by_even(w: &mut Walk, test: Test, asked: Asked, p: Parts) -> Test
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × AsksRest w.old test asked
        × Undoes asked.s asked.by p
        × (0 < p.twos)
    }
    ensures { KeptTest w.old w.new test result }
{
    let (s, a, undo) = (asked.s, asked.a, imm(p.undo));
    let count = word::bits(word::width_of(s)) as u64 - p.twos;
    let product = arith::bin(w, Dest::Fresh, BinOp::Mul, s, a, undo);
    let turned = arith::bin(w, Dest::Fresh, BinOp::Rol, s, product, imm(count));
    if !is_made(w.out, &w.t.values, product, BinOp::Mul, s, a, undo)
        || !is_turned(w.out, &w.t.values, turned, s, product, count)
    {
        return test;
    }
    at_most_quotient(asked, turned)
}

fn by_parts(w: &mut Walk, test: Test, asked: Asked) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test × AsksRest w.old test asked }
    ensures { KeptTest w.old w.new test result }
{
    let p = parts_of(asked.s, asked.by);
    if !undoes(asked.s, asked.by, p) {
        test
    } else if p.twos == 0 {
        by_odd(w, test, asked, p)
    } else {
        by_even(w, test, asked, p)
    }
}

/// How many rows of a block are read for other uses of a remainder.
const MAX_ROWS: u32 = 24;

fn computes_on(f: &Func, b: Label, rest: Operand) -> bool {
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    for k in 0..insts.len.min(MAX_ROWS) {
        let inst = f.insts[(insts.first as usize % INSTS + k as usize) % INSTS];
        let reads = match inst {
            Inst::Bin { lhs, rhs, .. } => same(lhs, rest) || same(rhs, rest),
            Inst::Move { src, .. } | Inst::Store { src, .. } => same(src, rest),
            Inst::Select { yes, no, .. } => same(yes, rest) || same(no, rest),
            Inst::Zext { src, .. } => same(reg(src), rest),
            _ => false,
        };
        if reads {
            return true;
        }
    }
    false
}

/// Whether the block or one after it wants the remainder itself.
fn is_wanted(f: &Func, b: Label, rest: Operand) -> bool {
    let follows = match f.blocks[b.id as usize % BLOCKS].term {
        Term::Branch { yes, no, .. } => computes_on(f, yes, rest) || computes_on(f, no, rest),
        _ => false,
    };
    follows || computes_on(f, b, rest)
}

/// A test of a remainder by a number against 0. Short numbers divide faster on narrow lanes.
pub fn of_remainder(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs: Operand::Imm { bits: 0 },
    } = test
    else {
        return test;
    };
    let is_not = match cond {
        Cond::Eq => false,
        Cond::Ne => true,
        _ => return test,
    };
    let Inst::Div {
        op: DivOp::Rem,
        s,
        lhs: Operand::Reg { reg: of },
        rhs: Operand::Imm { bits },
        ..
    } = def(w.out, &w.t.values, lhs)
    else {
        return test;
    };
    let a = reg(of);
    let key = Key::Divided {
        op: DivOp::Rem,
        s,
        lhs: a,
        rhs: Operand::Imm { bits },
    };
    let Some(found) = w.t.table.find(&w.analyses.dom, &key, w.block) else {
        return test;
    };
    let by = word::low(word::width_of(s), bits);
    if !same(found, lhs) || by > word::mask(width) || !is_local(&w.t.values, w.block, lhs) {
        return test;
    }
    if w.t.values.known_of(a).fits(Width::W16) || is_wanted(w.f, w.block, lhs) {
        return test;
    }
    by_parts(w, test, Asked { s, a, by, is_not })
}
