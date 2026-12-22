// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a part of one function is the same as a part of another.

ghost { from Rattle.check_reshape.specs.Paths use Sides, line_at };
ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.mid.types use Inst };
ghost { from native.List use get_or };
ghost { from std.List use map };

use crate::plain;
use ids::Run;
use mid::{Func, Inst, LISTS, Test};
use mid_func::operand;
use mid_pairs::insts;
use mid_pairs::pairs::{Pairs, Written};
use support::run;

pub fn operands(source: &Func, target: &Func, run: Run, run2: Run) -> bool
    ensures { result ≡ true → rows target.now.operands run2 ≡ rows source.now.operands run }
{
    if run.len != run2.len || !run::within(run, LISTS) || !run::within(run2, LISTS) {
        return false;
    }
    let mut same = true;
    for k in 0..run.len {
        same &= operand::same(
            source.operands[(run.first + k) as usize],
            target.operands[(run2.first + k) as usize],
        );
    }
    same
}

pub fn results(source: &Func, target: &Func, run: Run, run2: Run) -> bool
    ensures {
        result ≡ true
        → map (λ x. x.id) (rows target.now.results run2)
          ≡ map (λ x. x.id) (rows source.now.results run)
    }
{
    if run.len != run2.len || !run::within(run, LISTS) || !run::within(run2, LISTS) {
        return false;
    }
    let mut same = true;
    for k in 0..run.len {
        same &= source.results[(run.first + k) as usize].id
            == target.results[(run2.first + k) as usize].id;
    }
    same
}

fn sides(p: &Pairs) -> bool
    requires { p.now.nreads ≤ 6 }
    ensures { result ≡ true → Sides p.now }
{
    let mut same = p.alike;
    for k in 0..p.nreads {
        same &= operand::same(p.reads[k].source, p.reads[k].target);
    }
    match p.write {
        Written::Nothing => same,
        Written::Both { source, target } => same && source.id == target.id,
    }
}

pub fn test(a: Test, b: Test) -> bool
    ensures { result ≡ true → a ≡ b }
{
    operand::same_test(a, b)
}

/// Compares the lines that `inst` has no arm for. Kept out of `inst` so that its frame need not
/// hold a `Pairs`.
#[inline(never)]
fn paired(source: &Func, target: &Func, x: usize, y: usize) -> bool
    requires { (x < INSTS) × (y < INSTS) }
    ensures {
        result ≡ true → get_or target.now.insts y Inst.Nop ≡ get_or source.now.insts x Inst.Nop
    }
{
    let mut p = Pairs::new();
    insts::pair(&mut p, &source.insts[x], &target.insts[y]);
    sides(&p)
}

pub fn inst(source: &Func, target: &Func, x: usize, y: usize) -> bool
    requires { (x < INSTS) × (y < INSTS) }
    ensures { result ≡ true → line_at target.now y ≡ line_at source.now x }
{
    let a = &source.insts[x];
    let b = &target.insts[y];
    match *a {
        Inst::Nop => match *b {
            Inst::Nop => true,
            _ => false,
        },
        Inst::Move { dst, src } => match *b {
            Inst::Move {
                dst: dst2,
                src: src2,
            } => operand::same(src, src2) && dst.id == dst2.id,
            _ => false,
        },
        Inst::Call {
            callee,
            args,
            results: to,
        } => match *b {
            Inst::Call {
                callee: callee2,
                args: args2,
                results: to2,
            } => {
                callee.id == callee2.id
                    && operands(source, target, args, args2)
                    && results(source, target, to, to2)
            }
            _ => false,
        },
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        } => plain::bin(op, s, dst, lhs, rhs, *b),
        Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        } => plain::lanes(op, w, dst, lhs, rhs, *b),
        Inst::Load { w, dst, addr } => plain::load(w, dst, addr, *b),
        Inst::Store { w, addr, src } => plain::store(w, addr, src, *b),
        Inst::Zext { from, dst, src } => plain::zext(from, dst, src, *b),
        Inst::AssumeFits { w, dst, src } => plain::fits(w, dst, src, *b),
        Inst::Set { test, dst } => plain::set(test, dst, *b),
        Inst::Select { test, dst, yes, no } => plain::select(test, dst, yes, no, *b),
        Inst::Lea { dst, addr } => plain::lea(dst, addr, *b),
        Inst::Div {
            op,
            s,
            dst,
            lhs,
            rhs,
        } => plain::div(op, s, dst, lhs, rhs, *b),
        Inst::Un { op, s, dst, src } => plain::un(op, s, dst, src, *b),
        Inst::Sext { from, to, dst, src } => plain::sext(from, to, dst, src, *b),
        Inst::AssumeIs { dst, src, bits } => plain::assume_is(dst, src, bits, *b),
        Inst::Copy {
            dst,
            src,
            len,
            apart,
        } => plain::copy(dst, src, len, apart, *b),
        Inst::Address { dst, at } => plain::address(dst, at, *b),
        Inst::Havoc { dst } => plain::havoc(dst, *b),
        _ => paired(source, target, x, y),
    }
}
