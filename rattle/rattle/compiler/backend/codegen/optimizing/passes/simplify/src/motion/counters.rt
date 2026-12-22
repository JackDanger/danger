// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the counters of up to 32 bits that a loop's head tests against a bound. The walk writes their
//! steps and tests on whole words where nothing wraps, so that the steps for loops take them.

ghost { from Rattle.mid.specs.TheConstants use INSTS, REGS };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::analyses::Analyses;
use crate::ssa::roles::{Role, Roles};
use crate::values::eval;
use ids::{Label, Run};
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Cond, Func, INSTS, Inst, Operand, REGS, Reg, Term, Test};
use mid_func::operand::{reg, same};
use support::run;

/// The phi register of the block from which a row moves `read`.
fn phi_of(f: &Func, roles: &Roles, head: Label, rows: Run, read: Operand) -> Option<Reg>
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        let inst = f.insts[row as usize];
        if let Inst::Move {
            dst,
            src: Operand::Reg { reg: phi },
        } = inst
        {
            if let Role::Phi { block, .. } = roles.of[phi.id as usize % REGS] {
                if block.id == head.id && same(reg(dst), read) {
                    return Some(phi);
                }
            }
        }
    }
    None
}

/// What a loop's head keeps below a bound.
#[derive(Clone, Copy)]
struct Counter {
    read: Reg,
    phi: Reg,
    is_signed: bool,
}

fn stays(a: &Analyses, head: Label, to: Label) -> bool {
    (to.id as usize) < BLOCKS && a.loops.is_in(head, to)
}

fn counter_at(f: &Func, a: &Analyses, roles: &Roles, head: Label) -> Option<Counter> {
    let block = f.blocks[head.id as usize % BLOCKS];
    let term = block.term;
    let Term::Branch {
        test: Test::Int { cond, w, lhs, rhs },
        yes,
        no,
    } = term
    else {
        return None;
    };
    if !run::within(block.insts, INSTS) || (stays(a, head, yes) && stays(a, head, no)) {
        return None;
    }
    let on = if stays(a, head, yes) {
        cond
    } else {
        eval::negated(cond)
    };
    let (low, is_signed) = match on {
        Cond::Ult => (lhs, false),
        Cond::Ugt => (rhs, false),
        Cond::Slt => (lhs, true),
        Cond::Sgt => (rhs, true),
        _ => return None,
    };
    if w == Width::W64 || (is_signed && w != Width::W32) {
        return None;
    }
    let Operand::Reg { reg: read } = low else {
        return None;
    };
    let phi = phi_of(f, roles, head, block.insts, low)?;
    Some(Counter {
        read,
        phi,
        is_signed,
    })
}

/// The longest step of a counter. A signed one could pass the greatest number by a step above 1.
fn longest_step(is_signed: bool) -> u64 {
    if is_signed { 1 } else { 4096 }
}

/// The register that holds the counter's next value: a row adds a small number, in 32 bits.
fn next_of(f: &Func, read: Reg, most: u64) -> Option<Reg>
    requires { f.now.ninsts ≤ INSTS }
{
    for row in 0..f.ninsts {
        let inst = f.insts[row];
        if let Inst::Bin {
            op: BinOp::Add,
            s: Size::S32,
            dst,
            lhs,
            rhs: Operand::Imm { bits },
        } = inst
        {
            if same(lhs, reg(read)) && bits <= most {
                return Some(dst);
            }
        }
    }
    None
}

/// Whether the phi register takes only the next value and numbers that are not negative.
fn only_rises(f: &Func, phi: Reg, next: Reg) -> bool
    requires { f.now.ninsts ≤ INSTS }
{
    for row in 0..f.ninsts {
        if let Inst::Move { dst, src } = f.insts[row] {
            let rises = match src {
                Operand::Imm { bits } => bits <= i32::MAX as u64,
                Operand::Reg { reg } => reg.id == next.id,
            };
            if dst.id == phi.id && !rises {
                return false;
            }
        }
    }
    true
}

/// Each counter that is tried costs two looks through the function.
const MAX_COUNTERS: u32 = 64;

/// Marks what reads each counter, and the phi registers of those that are to be claimed not
/// negative. Returns whether it marked any.
pub fn mark(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    reads: &mut [bool; REGS],
    signed: &mut [bool; REGS],
) -> bool
    requires { Good f.now }
{
    let (mut tried, mut any) = (0, false);
    for b in 0..f.nblocks {
        if !a.loops.is_head[b] || tried >= MAX_COUNTERS {
            continue;
        }
        let Some(counter) = counter_at(f, a, roles, Label { id: b as u32 }) else {
            continue;
        };
        tried += 1;
        let Some(next) = next_of(f, counter.read, longest_step(counter.is_signed)) else {
            continue;
        };
        if !counter.is_signed || only_rises(f, counter.phi, next) {
            reads[counter.read.id as usize % REGS] = true;
            signed[counter.phi.id as usize % REGS] = counter.is_signed;
            any = true;
        }
    }
    any
}

/// Takes the marks off the first registers, which are those of the function that was marked.
pub fn clear(marks: &mut [bool; REGS], nregs: usize)
    requires { nregs ≤ REGS }
{
    for r in 0..nregs {
        marks[r] = false;
    }
}
