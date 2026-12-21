// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the steps ask of blocks and of runs of rows.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Checks.Versions use Off };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Walk.Conditions.Spans use Empties };
ghost { from Rattle.simplify.specs.Walk.Told use Live };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use check_reshape::Origin;
use ids::{Label, Run};
use mid::{Addr, BLOCKS, Base, Func, INSTS, Index, Inst, Operand, Reg, Term};
use mid_flow::graph::Graph;
use mid_func::build;
use mid_func::regs::writes_memory;
use support::run;

/// The rows of the block, or none if the function has no such block.
pub fn rows_of(f: &Func, b: Label) -> Run
    requires { Good f.now }
    ensures { Within_ result f.now.ninsts }
{
    if (b.id as usize) < f.nblocks {
        f.blocks[b.id as usize].insts
    } else {
        run::EMPTY
    }
}

/// The row that comes `k` rows into the run.
pub fn row_in(f: &Func, insts: Run, k: u32) -> Inst {
    f.insts[(insts.first as usize + k as usize) % INSTS]
}

pub fn is_empty(f: &Func, b: Label) -> bool
    requires { Good f.now }
{
    all_nops(f, rows_of(f, b))
}

pub fn all_nops(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { result ≡ true → Empties f.now insts }
{
    for k in insts.first..insts.first + insts.len {
        match f.insts[k as usize] {
            Inst::Nop => {}
            _ => return false,
        }
    }
    true
}

pub fn only_moves(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in insts.first..insts.first + insts.len {
        match f.insts[k as usize] {
            Inst::Nop | Inst::Move { .. } => {}
            _ => return false,
        }
    }
    true
}

/// Whether a row may write memory.
pub fn write_memory(f: &Func, insts: Run) -> bool {
    if !run::within(insts, INSTS) {
        return true;
    }
    for row in insts.first..insts.first + insts.len {
        if writes_memory(&f.insts[row as usize]) {
            return true;
        }
    }
    false
}

/// Where the block leads, if it is empty. Else the block.
pub fn past_bare(f: &Func, b: Label) -> Label
    requires { Good f.now }
{
    let term = f.blocks[b.id as usize % BLOCKS].term;
    match term {
        Term::Jump { to } if is_empty(f, b) => to,
        _ => b,
    }
}

/// What the rows move to the phi register.
pub fn input_in(f: &Func, insts: Run, phi: Reg) -> Option<Operand>
    ensures { Good f.now → Within_ insts f.now.ninsts → IfSome result (Live f.now) }
{
    if !run::within(insts, INSTS) {
        return None;
    }
    for row in insts.first..insts.first + insts.len {
        if let Inst::Move { dst, src } = f.insts[row as usize] {
            if dst.id == phi.id {
                return Some(src);
            }
        }
    }
    None
}

/// A block this short is read from its start.
const FEW_ROWS: u32 = 16;

fn writes_below(inst: Inst, phi: Reg) -> bool {
    matches!(inst, Inst::Move { dst, .. } if dst.id < phi.id)
}

/// The row after the write, where the rows are as `ssa` made them: phi registers have the lowest
/// numbers, and their writes end the block, the highest first.
fn past_write(f: &Func, insts: Run, phi: Reg) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { (insts.first ≤ result) × (result ≤ insts.first + insts.len) }
{
    let (mut low, mut high) = (insts.first, insts.first + insts.len);
    while low < high {
        let middle = low + (high - low) / 2;
        if writes_below(f.insts[middle as usize], phi) {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    low
}

/// The same in a long block, if the write stands where `ssa` put it.
fn input_in_place(f: &Func, insts: Run, phi: Reg) -> Option<Operand>
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { IfSome result (Live f.now) }
{
    if insts.len <= FEW_ROWS {
        return None;
    }
    let past = past_write(f, insts, phi);
    if past == insts.first {
        return None;
    }
    let (first, len) = (past - 1, 1);
    input_in(f, Run { first, len }, phi)
}

pub fn input_from(f: &Func, b: Label, phi: Reg) -> Option<Operand>
    requires { Good f.now × (b.id < f.now.nblocks) }
    ensures { IfSome result (Live f.now) }
{
    let insts = f.blocks[b.id as usize].insts;
    match input_in_place(f, insts, phi) {
        Some(input) => Some(input),
        None => input_in(f, insts, phi),
    }
}

/// Whether the block is a row of the order.
pub fn in_order(g: &Graph, b: Label) -> bool
    requires { Linked g.now }
    ensures { T result → InOrder g.now b.id }
{
    if b.id as usize >= BLOCKS {
        return false;
    }
    let rank = g.rank[b.id as usize] as usize;
    rank < g.norder && g.order[rank].id == b.id
}

/// Whether the address reads the register.
pub fn depends_on(at: Addr, r: Reg) -> bool
    ensures { result ≡ false → Off at r }
{
    let base = match at.base {
        Base::Reg { reg } => reg.id == r.id,
        Base::Area => false,
    };
    let index = match at.index {
        Index::Scaled { reg, .. } => reg.id == r.id,
        Index::None => false,
    };
    base || index
}

/// A new block that jumps to `to`.
pub fn way_to(out: &mut Func, origins: &mut [Origin], to: Label) -> Label
    requires { Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let new = build::label(out);
    origins[new.id as usize] = Origin::Inserted;
    build::start(out, new);
    build::end(out, new, Term::Jump { to });
    new
}
