// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In a loop of one store and few turns, the counter's step goes below the store, where `expand`
//! looks for it.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from RattleLemmas.Options use IfSome };

use crate::sink::packs::check::From;
use expand::fills::MAX_EXPECTED;
use ids::Run;
use mid::{Addr, Base, BinOp, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{reg, same};

/// What the line gives, if it adds 1.
fn step_of(inst: Inst) -> Option<Reg> {
    match inst {
        Inst::Bin {
            op: BinOp::Add,
            dst,
            rhs: Operand::Imm { bits: 1 },
            ..
        } => Some(dst),
        _ => None,
    }
}

fn names(addr: Addr, r: Reg) -> bool {
    matches!(addr.base, Base::Reg { reg } if reg.id == r.id)
        || matches!(addr.index, Index::Scaled { reg, .. } if reg.id == r.id)
}

/// Whether the line is a load or a store that leaves the register alone.
fn passes(inst: Inst, r: Reg) -> bool {
    match inst {
        Inst::Load { dst, addr, .. } => dst.id != r.id && !names(addr, r),
        Inst::Store { addr, src, .. } => !same(src, reg(r)) && !names(addr, r),
        _ => false,
    }
}

/// The rows from the step to the store, if the block is such a loop.
fn early_step(f: &Func, b: usize) -> Option<Run>
    requires { Good f.now × (b < f.now.nblocks) }
    ensures { IfSome result λ it. (0 < it.len) × (it.first + it.len ≤ f.now.ninsts) }
{
    let insts = f.blocks[b].insts;
    let Term::Branch {
        test: Test::Int {
            rhs: Operand::Imm { bits: end },
            ..
        },
        yes,
        ..
    } = f.blocks[b].term
    else {
        return None;
    };
    if yes.id as usize != b || end > MAX_EXPECTED as u64 || insts.len < 4 || insts.len > 5 {
        return None;
    }
    let store = insts.first + insts.len - 2;
    let Inst::Store { .. } = f.insts[store as usize] else {
        return None;
    };
    for first in insts.first + 1..store {
        if let Some(sum) = step_of(f.insts[first as usize])
            && passes(f.insts[first as usize + 1], sum)
            && passes(f.insts[store as usize], sum)
        {
            let len = store + 1 - first;
            return Some(Run { first, len });
        }
    }
    None
}

fn put_first_last(f: &Func, out: &mut Func, from: &mut From, rows: Run)
    requires { Good f.now × Sized out.old × (0 < rows.len) × (rows.first + rows.len ≤ f.now.ninsts) }
    ensures { Sized out.new }
{
    let last = rows.first + rows.len - 1;
    for row in rows.first..last {
        out.insts[row as usize] = f.insts[row as usize + 1];
        from[row as usize] = row + 1;
    }
    out.insts[last as usize] = f.insts[rows.first as usize];
    from[last as usize] = rows.first;
}

pub fn has_one(f: &Func) -> bool
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        if early_step(f, b).is_some() {
            return true;
        }
    }
    false
}

/// `out` is a copy of `f`, row for row.
pub fn step_late(f: &Func, out: &mut Func, from: &mut From)
    requires { Good f.now × Sized out.old }
    ensures { Sized out.new }
{
    for row in 0..f.ninsts {
        from[row] = row as u32;
    }
    for b in 0..f.nblocks {
        if let Some(rows) = early_step(f, b) {
            put_first_last(f, out, from, rows);
        }
    }
}
