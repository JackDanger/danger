// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the registers whose upper half nothing reads, and that a dropped cut would reach.

ghost { from Rattle.mid_func.specs.Filled use Room };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::cleanup::loose::reading::{Two, of_line, of_test};
use crate::cleanup::loose::{Tables, rows, turn_of};
use crate::edit;
use crate::edit::Written;
use ids::Class;
use mid::{Func, Inst, Operand, REGS, Term};
use mid_func::operand::reg;
use mid_func::regs::Regs;

/// How many times the marks are passed over the rows. Each loop around a row may take one more.
const MAX_PASSES: u32 = 8;

fn has(set: &[bool; REGS], a: Operand) -> bool {
    match a {
        Operand::Reg { reg } => set[reg.id as usize % REGS],
        Operand::Imm { .. } => false,
    }
}

/// Returns whether the register is new to the set.
fn add(set: &mut [bool; REGS], a: Operand) -> bool {
    let Operand::Reg { reg } = a else {
        return false;
    };
    let is_new = !set[reg.id as usize % REGS];
    set[reg.id as usize % REGS] = true;
    is_new
}

fn add_both(set: &mut [bool; REGS], two: Two) -> bool {
    add(set, two.a) | add(set, two.b)
}

fn add_listed(set: &mut [bool; REGS], list: &Regs)
    requires { Room list.now }
{
    for k in 0..list.len {
        add(set, reg(list.regs[k]));
    }
}

pub fn is_float(f: &Func, a: Operand) -> bool {
    match a {
        Operand::Reg { reg } => f.classes[reg.id as usize % REGS] == Class::Float,
        Operand::Imm { .. } => false,
    }
}

/// Whether the line has a form that selection takes, and that lets upper halves through.
fn may_turn(f: &Func, inst: Inst) -> bool {
    match inst {
        Inst::Lanes { lhs, rhs, .. } if !(is_float(f, lhs) && is_float(f, rhs)) => false,
        _ => turn_of(inst).is_some(),
    }
}

/// Whether the line clears the upper half, or computes one.
fn begins(f: &Func, inst: Inst) -> bool {
    match turn_of(inst) {
        Some(turn) => turn.cuts || (matches!(inst, Inst::Lanes { .. }) && may_turn(f, inst)),
        None => false,
    }
}

fn may_begin(f: &Func, t: &Tables, inst: Inst) -> bool {
    match edit::written_by(&inst) {
        Written::One { dst } => begins(f, inst) && !has(&t.whole, reg(dst)),
        _ => false,
    }
}

fn mark_row(f: &Func, t: &mut Tables, row: usize, list: &mut Regs)
    requires { Good f.now × (row < f.now.ninsts) × Room list.old }
    ensures { Room list.new }
{
    let inst = rows::line(f, row);
    match of_line(inst) {
        Some(it) if it.stays || may_turn(f, inst) => {
            add_both(&mut t.whole, it.whole);
        }
        _ => {
            rows::list_line(f, inst, list);
            add_listed(&mut t.whole, list);
        }
    }
}

fn mark_end(f: &Func, t: &mut Tables, b: usize, list: &mut Regs)
    requires { Good f.now × (b < f.now.nblocks) × Room list.old }
    ensures { Room list.new }
{
    if let Term::Branch { test, .. } = f.blocks[b].term {
        add_both(&mut t.whole, of_test(test));
        return;
    }
    rows::list_end(f, b, list);
    add_listed(&mut t.whole, list);
}

/// Marks what some line or end reads whole. The halves of a vector register stay as they are.
fn mark_roots(f: &Func, t: &mut Tables)
    requires { Good f.now }
{
    for r in 0..f.nregs {
        t.whole[r] = matches!(f.classes[r], Class::Low | Class::High);
        t.loose[r] = false;
    }
    let mut list = Regs::new();
    for b in 0..f.nblocks {
        mark_end(f, t, b, &mut list);
    }
    for row in 0..f.ninsts {
        mark_row(f, t, row, &mut list);
    }
}

/// What is passed to a register that is read whole is read whole. Returns whether a mark is new.
fn pass_back(f: &Func, t: &mut Tables) -> bool
    requires { Good f.now }
{
    let mut is_new = false;
    let mut row = f.ninsts;
    while row > 0 {
        row -= 1;
        let inst = f.insts[row];
        if let (Written::One { dst }, Some(it)) = (edit::written_by(&inst), of_line(inst)) {
            if has(&t.whole, reg(dst)) {
                is_new |= add_both(&mut t.whole, it.passed);
            }
        }
    }
    is_new
}

fn pass_on(f: &Func, t: &mut Tables) -> bool
    requires { Good f.now }
{
    let mut is_new = false;
    for row in 0..f.ninsts {
        let inst = f.insts[row];
        if let (Written::One { dst }, Some(it)) = (edit::written_by(&inst), of_line(inst)) {
            if may_begin(f, t, inst) || has(&t.loose, it.passed.a) || has(&t.loose, it.passed.b) {
                is_new |= add(&mut t.loose, reg(dst));
            }
        }
    }
    is_new
}

fn has_cut(f: &Func) -> bool
    requires { Good f.now }
{
    for row in 0..f.ninsts {
        if begins(f, f.insts[row]) {
            return true;
        }
    }
    false
}

fn has_spare_cut(f: &Func, t: &Tables) -> bool
    requires { Good f.now }
{
    for row in 0..f.ninsts {
        if may_begin(f, t, f.insts[row]) {
            return true;
        }
    }
    false
}

fn settles_back(f: &Func, t: &mut Tables) -> bool
    requires { Good f.now }
{
    for pass in 0..MAX_PASSES {
        if !pass_back(f, t) {
            return true;
        }
    }
    false
}

/// Leaves the answer in `t.loose`. Returns whether there is one, with a register in it.
pub fn find(f: &Func, t: &mut Tables) -> bool
    requires { Good f.now }
{
    if !has_cut(f) {
        return false;
    }
    mark_roots(f, t);
    if !has_spare_cut(f, t) || !settles_back(f, t) {
        return false;
    }
    for pass in 0..MAX_PASSES {
        if !pass_on(f, t) {
            return pass > 0;
        }
    }
    false
}
