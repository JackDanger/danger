// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dead code elimination by mark and sweep. A register is needed if it is read by an instruction
//! with an effect, by a terminator, or by an instruction that writes a needed register.

ghost { from Rattle.mid.specs.Graph use graph, line_of };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost {
  from Rattle.mid.specs.Shape use
    Below as Below_, InstRuns, Shaped, Within as Within_, addr_regs, base_regs, index_regs,
    line_reads, operand_regs
};
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid_flow.specs.Same use SameEdges };
ghost { from Rattle.mid_func.specs.Filled use ids_of };
ghost {
  from Rattle.simplify.specs.Bounds.Marks use
    Dropped, Ended, Final, Fresh, Grew, Held as Held_, Linked, Nothing, Rooted, Roots, RowsOk,
    Settled, Sizes, Steps, Work, effect_of
};
ghost { from Rattle.simplify_theory.specs.Swept use Swept };

use crate::edit;
use crate::edit::Written;
use crate::link::Link;
use crate::ssa::roles::Roles;
use crate::walk::state::Stage;
use ids::Run;
use mid::{Addr, Base, Func, INSTS, Index, Inst, Operand, REGS, Reg, Test, UnOp};
use mid_flow::loops::Loops;
use mid_func::regs;
use mid_func::regs::{Regs, reads, term_reads};

#[derive(Drop)]
pub struct Tables {
    pub needed: [bool; REGS],
    /// For each register, the list of rows without an effect that write it, but for earlier havocs
    /// and those whose reads were marked at once.
    pub writers: [Link; REGS],
    pub next: [Link; INSTS],
    pub queue: [Reg; REGS],
    pub nqueued: usize,
    pub regs: Regs,
}

impl Tables {
    fn need(&mut self, reg: Reg)
        requires { Held_ self.old × (reg.id < REGS) }
        ensures { Grew self.old self.new (reg.id ∷ []) }
    {
        if !self.needed[reg.id as usize] {
            self.needed[reg.id as usize] = true;
            self.queue[self.nqueued] = reg;
            self.nqueued += 1;
        }
    }

    fn need_operand(&mut self, operand: Operand)
        requires { Held_ self.old × Below_ REGS (operand_regs operand) }
        ensures { Grew self.old self.new (operand_regs operand) }
    {
        if let Operand::Reg { reg } = operand {
            self.need(reg);
        }
    }

    fn need_both(&mut self, lhs: Operand, rhs: Operand)
        requires { Held_ self.old × Below_ REGS (operand_regs lhs) × Below_ REGS (operand_regs rhs) }
        ensures { Grew self.old self.new (operand_regs lhs ++ operand_regs rhs) }
    {
        self.need_operand(lhs);
        self.need_operand(rhs);
    }

    fn need_base(&mut self, base: Base)
        requires { Held_ self.old × Below_ REGS (base_regs base) }
        ensures { Grew self.old self.new (base_regs base) }
    {
        if let Base::Reg { reg } = base {
            self.need(reg);
        }
    }

    fn need_index(&mut self, index: Index)
        requires { Held_ self.old × Below_ REGS (index_regs index) }
        ensures { Grew self.old self.new (index_regs index) }
    {
        if let Index::Scaled { reg, .. } = index {
            self.need(reg);
        }
    }

    fn need_addr(&mut self, addr: Addr)
        requires {
            Held_ self.old × Below_ REGS (base_regs addr.base) × Below_ REGS (index_regs addr.index)
        }
        ensures { Grew self.old self.new (addr_regs addr) }
    {
        self.need_base(addr.base);
        self.need_index(addr.index);
    }

    /// Marks the registers of `t.regs`.
    fn mark_needed(&mut self)
        requires { Held_ self.old × Below_ REGS (ids_of self.old.regs) }
        ensures { Grew self.old self.new (ids_of self.old.regs) }
    {
        for k in 0..self.regs.len {
            let reg = self.regs.regs[k];
            if !self.needed[reg.id as usize] {
                self.needed[reg.id as usize] = true;
                self.queue[self.nqueued] = reg;
                self.nqueued += 1;
            }
        }
    }
}

/// Marks the registers that the row reads. The commonest rows need no list of them.
fn need_reads(f: &Func, t: &mut Tables, inst: &Inst)
    requires {
        Sized f.now
        × Held_ t.old
        × InstRuns f.now inst.now
        × Below_ REGS (line_reads (line_of f.now inst.now))
    }
    ensures { Grew t.old t.new (line_reads (line_of f.now inst.now)) }
{
    match *inst {
        Inst::Move { src, .. } => t.need_operand(src),
        Inst::Bin { lhs, rhs, .. } => t.need_both(lhs, rhs),
        Inst::Load { addr, .. } => t.need_addr(addr),
        Inst::Lea { addr, .. } => t.need_addr(addr),
        Inst::Store { addr, src, .. } => {
            t.need_addr(addr);
            t.need_operand(src);
        }
        Inst::Zext { src, .. } => t.need(src),
        Inst::Set {
            test: Test::Int { lhs, rhs, .. },
            ..
        } => t.need_both(lhs, rhs),
        Inst::Havoc { .. } => {}
        _ => need_listed(f, t, inst),
    }
}

/// The same for a row of any kind.
fn need_listed(f: &Func, t: &mut Tables, inst: &Inst)
    requires {
        Sized f.now
        × Held_ t.old
        × InstRuns f.now inst.now
        × Below_ REGS (line_reads (line_of f.now inst.now))
    }
    ensures { Grew t.old t.new (line_reads (line_of f.now inst.now)) }
{
    reads(f, inst, &mut t.regs);
    t.mark_needed();
}

/// In the early stage an `AssumeFits` of a needed register stays, for what it tells the next walk.
pub fn sweep(f: &mut Func, roles: &Roles, loops: &Loops, t: &mut Tables, stage: Stage)
    requires { Sized f.old × Shaped f.old × Sizes t.old }
    ensures {
        Sized f.new
        × Shaped f.new
        × Sizes t.new
        × Swept (graph f.old) (graph f.new)
        × SameEdges f.old f.new
    }
{
    mark(f, t);
    for b in 0..f.nblocks {
        let settles = stage == Stage::Early && loops.depth[b] > 0;
        sweep_block(f, roles, t, f.blocks[b].insts, stage, settles);
    }
}

/// Leaves in `t.needed` the registers that are needed.
fn mark(f: &Func, t: &mut Tables)
    requires { Sized f.now × Shaped f.now × Sizes t.old }
    ensures { Final f.now t.new }
{
    for r in 0..f.nregs {
        t.needed[r] = false;
        t.writers[r] = Link::End;
    }
    t.nqueued = 0;
    mark_roots(f, t);
    while t.nqueued > 0 {
        t.nqueued -= 1;
        let mut link = t.writers[t.queue[t.nqueued].id as usize];
        while let Link::Row { row } = link {
            need_reads(f, t, &f.insts[row as usize]);
            link = t.next[row as usize];
        }
    }
}

fn sweep_block(f: &mut Func, roles: &Roles, t: &Tables, insts: Run, stage: Stage, settles: bool)
    requires {
        Sized f.old
        × RowsOk f.old
        × Linked f.old t.now
        × Held_ t.now
        × Within_ insts f.old.ninsts
        × Shaped f.old
    }
    ensures {
        Sized f.new
        × RowsOk f.new
        × Linked f.new t.now
        × Steps t.now stage f.old f.new insts.first (insts.first + insts.len)
        × (f.new.ninsts ≡ f.old.ninsts)
        × Shaped f.new
    }
{
    for row in insts.first..insts.first + insts.len {
        drop_if_dead(f, t, row as usize, stage);
        if settles {
            settle_havoc(f, roles, t, insts, row as usize);
        }
    }
}

pub fn divides(f: &Func) -> bool
    requires { Sized f.now }
{
    for row in 0..f.ninsts {
        if let Inst::Div { .. } = f.insts[row] {
            return true;
        }
    }
    false
}

/// A prefetch stays for its time.
fn has_effect(inst: &Inst) -> bool
    ensures { result ≡ effect_of inst.now }
{
    match *inst {
        Inst::Un { op, .. } => op == UnOp::Prefetch,
        _ => regs::writes_memory(inst),
    }
}

/// Whether the row is listed under what it writes, until that is needed. `settle_havoc` looks there
/// for the last havoc that writes a register: an earlier one is a row that no block holds any more,
/// and rows are visited from the last.
fn waits(inst: &Inst, t: &Tables, dst: Reg) -> bool
    requires { (length t.now.needed ≡ REGS) × (length t.now.writers ≡ REGS) × (dst.id < REGS) }
{
    if let Inst::Havoc { .. } = *inst {
        return match t.writers[dst.id as usize] {
            Link::End => true,
            Link::Row { .. } => false,
        };
    }
    !t.needed[dst.id as usize]
}

/// Marks what the row reads if it has an effect or writes what is needed, and if not lists it under
/// what it writes.
fn note_row(f: &Func, t: &mut Tables, row: usize)
    requires {
        Sized f.now
        × Shaped f.now
        × (row < f.now.ninsts)
        × Work f.now t.old (row + 1) Nothing
        × Rooted f.now t.old (row + 1)
    }
    ensures {
        Work f.now t.new row Nothing
        × Rooted f.now t.new row
        × (Ended f.now t.old f.now.nblocks → Ended f.now t.new f.now.nblocks)
    }
{
    let inst = &f.insts[row];
    if has_effect(inst) {
        need_reads(f, t, inst);
    } else if let Written::One { dst } = edit::written_by(inst) {
        if waits(inst, t, dst) {
            t.next[row] = t.writers[dst.id as usize];
            t.writers[dst.id as usize] = Link::Row { row: row as u32 };
        } else {
            need_reads(f, t, inst);
        }
    }
}

/// Goes from the last row to the first, since most rows that read a register follow what writes it.
fn mark_roots(f: &Func, t: &mut Tables)
    requires { Sized f.now × Shaped f.now × Held_ t.old × Fresh f.now t.old }
    ensures { Roots f.now t.new }
{
    for b in 0..f.nblocks {
        term_reads(f, &f.blocks[b].term, &mut t.regs);
        t.mark_needed();
    }
    let mut row = f.ninsts;
    while row > 0 {
        row -= 1;
        note_row(f, t, row);
    }
}

fn drop_if_dead(f: &mut Func, t: &Tables, row: usize, stage: Stage)
    requires { Sized f.old × RowsOk f.old × (row < f.old.ninsts) × Held_ t.now }
    ensures { Sized f.new × Dropped t.now stage f.old f.new row }
{
    let inst = &f.insts[row];
    if has_effect(inst) {
        return;
    }
    if let Written::One { dst } = edit::written_by(inst) {
        if t.needed[dst.id as usize] {
            return;
        }
    }
    if let Inst::AssumeFits { src, .. } = *inst {
        if stage == Stage::Early && t.needed[src.id as usize] {
            return;
        }
    }
    f.insts[row] = Inst::Nop;
}

/// If this row moves a havoc's result from another block to a phi register, the havoc becomes a
/// move of 0, which is one of the values that it may give. The next walk propagates the constant,
/// so no register holds it round a loop. Outside loops the two registers share a place, which saves
/// the move.
fn settle_havoc(f: &mut Func, roles: &Roles, t: &Tables, block: Run, row: usize)
    requires { Sized f.old × RowsOk f.old × (row < f.old.ninsts) × Held_ t.now × Linked f.old t.now }
    ensures { Sized f.new × Settled f.old f.new }
{
    let Inst::Move {
        dst,
        src: Operand::Reg { reg },
    } = f.insts[row]
    else {
        return;
    };
    let Link::Row { row: writer } = t.writers[reg.id as usize] else {
        return;
    };
    let is_local = block.first <= writer && (writer as usize) < row;
    if let Inst::Havoc { dst: any } = f.insts[writer as usize] {
        if roles.is_phi(dst) && !is_local {
            let src = Operand::Imm { bits: 0 };
            f.insts[writer as usize] = Inst::Move { dst: any, src };
        }
    }
}
