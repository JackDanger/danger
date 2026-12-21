// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for chains of one associative operation in which an operand arrives late and is taken
//! early, as the newest word in a round of a hash. It times each line from its operands, going
//! round the loops a few times, so that what a loop carries comes out late. The walk reorders what
//! it marks, and is right whatever is marked.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::link::Link;
use crate::ssa::roles::{Role, Roles};
use crate::walk::chains::costs::{associates, latency};
use crate::walk::chains::{costs, order};
use ids::{Label, Run};
use machine::Size;
use mid::{BLOCKS, BinOp, Func, INSTS, Inst, Operand, REGS, Reg, Term};
use mid_flow::graph::EDGES;
use mid_func::regs::{Regs, reads, term_reads, writes};

/// The last pass marks the chains.
const PASSES: u32 = 3;

#[derive(Drop)]
pub struct Arrivals {
    /// Whether any chain is marked.
    pub any: bool,
    /// The register is a link of a chain that is to be reordered.
    pub marked: [bool; REGS],
    /// The one reader of the register is the same operation, in the same block.
    pub inner: [bool; REGS],
    /// For an operand that is to go last, more than 0, and more the later it arrives.
    pub late: [u32; REGS],
    pub time: [u32; REGS],
    pub readers: [u32; REGS],
    pub writer: [Link; REGS],
    /// For a phi register, its latest input so far. At a loop's head it counts from `start`.
    pub input: [u32; REGS],
    /// When the loop that the block heads was entered, and in which pass.
    pub start: [u32; BLOCKS],
    pub pass_of: [u32; BLOCKS],
    pub pass: u32,
    /// What was computed before the last call or the last entry into a loop is there by this time.
    pub floor: u32,
    pub latest: u32,
    /// The rows of the current block, and of those that lead to it alone.
    pub rows: Run,
}

pub fn at(reg: Reg) -> usize
    ensures { result < REGS }
{
    reg.id as usize % REGS
}

/// Whether one block alone leads to `b`, by a jump, and its rows end where those of `b` start.
fn is_only_way(f: &Func, a: &Analyses, b: Label) -> bool {
    let preds = a.graph.preds[b.id as usize % BLOCKS];
    let from = a.graph.sources[preds.first as usize % EDGES];
    let before = &f.blocks[from.id as usize % BLOCKS];
    let end = before.insts.first.wrapping_add(before.insts.len);
    preds.len == 1
        && matches!(before.term, Term::Jump { .. })
        && end == f.blocks[b.id as usize % BLOCKS].insts.first
}

impl Arrivals {
    pub fn is_marked(&self, reg: Reg) -> bool {
        self.any && self.marked[at(reg)]
    }

    pub fn is_inner(&self, operand: Operand) -> bool {
        match operand {
            Operand::Reg { reg } => self.inner[at(reg)],
            Operand::Imm { .. } => false,
        }
    }

    pub fn lateness(&self, reg: Reg) -> u32 {
        self.late[at(reg)]
    }

    pub fn time_of(&self, operand: Operand) -> u32 {
        match operand {
            Operand::Reg { reg } => self.time[at(reg)],
            Operand::Imm { .. } => 0,
        }
    }

    /// The line of the current block that writes the operand for one reader, or `Nop`.
    pub fn sole_writer(&self, f: &Func, operand: Operand) -> Inst
        requires { Good f.now }
    {
        let Operand::Reg { reg } = operand else {
            return Inst::Nop;
        };
        let Link::Row { row } = self.writer[at(reg)] else {
            return Inst::Nop;
        };
        if self.readers[at(reg)] == 1
            && self.rows.first <= row
            && row - self.rows.first < self.rows.len
        {
            f.insts[row as usize % INSTS]
        } else {
            Inst::Nop
        }
    }

    fn count_reads(&mut self, list: &Regs)
        requires { Room_ list.now }
    {
        for k in 0..list.len {
            let r = at(list.regs[k]);
            self.readers[r] = self.readers[r].saturating_add(1);
        }
    }

    fn count_block(&mut self, f: &Func, b: Label, list: &mut Regs)
        requires { Good f.now × (b.id < f.now.nblocks) × Room_ list.old }
        ensures { Room_ list.new }
    {
        let block = &f.blocks[b.id as usize];
        self.pass_of[b.id as usize] = 0;
        for row in block.insts.first..block.insts.first + block.insts.len {
            reads(f, &f.insts[row as usize], list);
            self.count_reads(list);
            if let Written::One { dst } = edit::written_by(&f.insts[row as usize]) {
                self.writer[at(dst)] = Link::Row { row };
            }
        }
        term_reads(f, &block.term, list);
        self.count_reads(list);
    }

    /// Notes whether the operand is the link before a line with this operation.
    fn note_link(&mut self, f: &Func, op: BinOp, s: Size, operand: Operand)
        requires { Good f.now }
    {
        if let Inst::Bin {
            op: own,
            s: size,
            dst,
            ..
        } = self.sole_writer(f, operand)
        {
            if own == op && size == s && associates(op) {
                self.inner[at(dst)] = true;
                self.any = true;
            }
        }
    }

    /// A block that only the rows so far lead to goes on with them, as a copy of a turn does.
    fn enter(&mut self, f: &Func, a: &Analyses, b: Label)
        requires { Good f.now × (b.id < f.now.nblocks) }
    {
        let insts = f.blocks[b.id as usize].insts;
        let end = self.rows.first.wrapping_add(self.rows.len);
        if end == insts.first && is_only_way(f, a, b) {
            self.rows.len = self.rows.len.wrapping_add(insts.len);
        } else {
            self.rows = insts;
        }
    }

    fn link_block(&mut self, f: &Func, a: &Analyses, b: Label)
        requires { Good f.now × (b.id < f.now.nblocks) }
    {
        let insts = f.blocks[b.id as usize].insts;
        self.enter(f, a, b);
        for row in insts.first..insts.first + insts.len {
            if let Inst::Bin {
                op,
                s,
                lhs,
                rhs,
                ..
            } = f.insts[row as usize]
            {
                self.note_link(f, op, s, lhs);
                self.note_link(f, op, s, rhs);
            }
        }
    }

    /// An input that enters a loop is there when the loop starts.
    fn feed(&mut self, a: &Analyses, phi: Reg, block: Label, src: Operand) {
        let b = block.id as usize % BLOCKS;
        let time = self.time_of(src);
        if !a.loops.is_head[b] {
            self.input[at(phi)] = self.input[at(phi)].max(time);
        } else if self.pass_of[b] == self.pass {
            self.input[at(phi)] = self.input[at(phi)].max(time.saturating_sub(self.start[b]));
        }
    }

    fn take(&mut self, a: &Analyses, phi: Reg, block: Label) -> u32 {
        let input = self.input[at(phi)];
        self.input[at(phi)] = 0;
        if a.loops.is_head[block.id as usize % BLOCKS] {
            self.floor.saturating_add(input)
        } else {
            input
        }
    }

    fn time_move(&mut self, a: &Analyses, roles: &Roles, dst: Reg, src: Operand) {
        if let Role::Phi { block, .. } = roles.of[at(dst)] {
            return self.feed(a, dst, block, src);
        }
        let mut time = self.time_of(src);
        if let Operand::Reg { reg } = src {
            if let Role::Phi { block, .. } = roles.of[at(reg)] {
                time = self.take(a, reg, block);
            }
        }
        self.done(dst, time);
    }

    fn done(&mut self, dst: Reg, time: u32) {
        self.time[at(dst)] = time;
        self.latest = self.latest.max(time);
    }

    fn time_call(&mut self, results: &Regs)
        requires { Room_ results.now }
    {
        self.floor = self.latest.saturating_add(1);
        self.latest = self.floor;
        for k in 0..results.len {
            self.time[at(results.regs[k])] = self.floor;
        }
    }

    fn latest_of(&self, list: &Regs) -> u32
        requires { Room_ list.now }
    {
        let mut time = self.floor;
        for k in 0..list.len {
            time = time.max(self.time[at(list.regs[k])]);
        }
        time
    }

    fn time_line(&mut self, f: &Func, a: &Analyses, roles: &Roles, row: u32, list: &mut Regs)
        requires { Good f.now × (row < f.now.ninsts) × Room_ list.old }
        ensures { Room_ list.new }
    {
        let inst = f.insts[row as usize];
        match inst {
            Inst::Move { dst, src } => self.time_move(a, roles, dst, src),
            Inst::Call { .. } => {
                writes(f, &inst, list);
                self.time_call(list);
            }
            Inst::Bin {
                op,
                s,
                dst,
                lhs,
                rhs,
            } if associates(op) => {
                let link = costs::Link { op, s };
                self.time[at(dst)] = self.time_of_pair(f, link, lhs, rhs);
                if self.pass == PASSES {
                    order::mark(self, f, link, dst, lhs, rhs);
                }
                self.done(dst, self.time[at(dst)]);
            }
            _ => {
                if let Written::One { dst } = edit::written_by(&inst) {
                    reads(f, &inst, list);
                    self.done(dst, self.latest_of(list).saturating_add(latency(inst)));
                }
            }
        }
    }

    fn time_block(&mut self, f: &Func, a: &Analyses, roles: &Roles, b: Label, list: &mut Regs)
        requires { Good f.now × (b.id < f.now.nblocks) × Room_ list.old }
        ensures { Room_ list.new }
    {
        let insts = f.blocks[b.id as usize].insts;
        self.enter(f, a, b);
        if a.loops.is_head[b.id as usize] {
            self.floor = self.latest;
            self.start[b.id as usize] = self.floor;
        }
        self.pass_of[b.id as usize] = self.pass;
        for row in insts.first..insts.first + insts.len {
            self.time_line(f, a, roles, row, list);
        }
    }

    fn clear(&mut self, f: &Func)
        requires { Good f.now }
    {
        self.any = false;
        for r in 0..f.nregs {
            self.marked[r] = false;
            self.inner[r] = false;
            self.late[r] = 0;
            self.time[r] = 0;
            self.readers[r] = 0;
            self.writer[r] = Link::End;
            self.input[r] = 0;
        }
    }

    pub fn fill(&mut self, f: &Func, a: &Analyses, roles: &Roles)
        requires { Good f.now × Analyzed a.now f.now }
    {
        let mut list = Regs::new();
        self.clear(f);
        for i in 0..a.graph.norder {
            self.count_block(f, a.graph.order[i], &mut list);
        }
        for i in 0..a.graph.norder {
            self.link_block(f, a, a.graph.order[i]);
        }
        if !self.any {
            return;
        }
        self.any = false;
        let first = if a.has_loop() { 1 } else { PASSES };
        for pass in first..PASSES + 1 {
            self.pass = pass;
            self.floor = 0;
            self.latest = 0;
            for i in 0..a.graph.norder {
                self.time_block(f, a, roles, a.graph.order[i], &mut list);
            }
        }
    }
}
