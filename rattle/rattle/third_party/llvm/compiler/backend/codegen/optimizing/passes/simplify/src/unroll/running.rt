//===- LoopUnroll.cpp - Loop unroller pass --------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Runs a loop on the numbers that it starts from, to count its turns and to price what is left of
//! them once those numbers are folded. A test of anything else takes both ways. It follows numbers
//! and addresses of the area through the frame, as the walk does once the turns stand in a line.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.TheConstants use unroll-counted-MEMBERS as MEMBERS };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Listed };

use crate::edit;
use crate::edit::Written;
use crate::unroll::counted::{MAX_TRIPS, MEMBERS};
use crate::unroll::frame::{AREA, Frame};
use crate::unroll::measure::{capped, cost_of};
use crate::values::{eval, floats};
use crate::walk::memory::address::factor;
use ids::{Label, Run};
use machine::Size;
use mid::{
    Addr, BLOCKS, Base, DivOp, Func, INSTS, Index, Inst, Operand, Otherwise, REGS, Reg, Term, Test,
};
use mid_func::operand::reg;
use mid_func::regs::edges;
use support::word;

/// What a register held, and the turn that wrote it.
#[derive(Clone, Copy)]
pub struct Cell {
    pub turn: u64,
    pub number: Option<u64>,
}

#[derive(Drop)]
pub struct Tables {
    pub cells: [Cell; REGS],
    /// The last turn that reached each block.
    pub reached: [u64; BLOCKS],
    /// Turns are numbered across loops, and those before `first` are of others.
    pub first: u64,
    pub turn: u64,
    /// A turn of the loop in hand has reached a call.
    pub calls: bool,
    /// A turn has divided by a number that the loop carries, which unrolling makes a constant.
    pub divides: bool,
    /// The turn in hand has decided a test.
    pub decides: bool,
    pub frame: Frame,
    /// Another way through this turn doesn't pass the block in hand.
    pub is_aside: bool,
}

/// The most rows that the copies of a loop may hold before they are folded.
const MAX_ROWS: u32 = 6000;

/// What a branch and a switch that stay cost.
const BRANCH_COST: u32 = 2;

const SWITCH_COST: u32 = 8;

/// What a call costs, and the most turns of a loop that reaches one.
const CALL_COST: u32 = 12;

const MAX_CALLING_TRIPS: u32 = 8;

/// The same for a loop whose divisors become constants, as one over the digits of a number.
pub const MAX_DIVIDING_TRIPS: u32 = 10;

/// The number that a line above the loop gave the register.
fn number_above(f: &Func, writers: &[u32; REGS], r: Reg) -> Option<u64> {
    let row = writers[r.id as usize % REGS] as usize;
    if row >= f.ninsts || row >= INSTS {
        return None;
    }
    match f.insts[row] {
        Inst::Move {
            dst,
            src: Operand::Imm { bits },
        } if dst.id == r.id => Some(bits),
        Inst::Lea {
            dst,
            addr: Addr {
                base: Base::Area,
                index: Index::None,
                disp,
            },
        } if dst.id == r.id => Some(word::add(AREA, word::unsigned(disp as i64))),
        _ => None,
    }
}

/// What the next walk folds. It leaves a remainder to the last, unless a mask gives it.
fn divided(op: DivOp, s: Size, lhs: u64, rhs: u64) -> Option<u64> {
    let a = word::low(word::width_of(s), lhs);
    let b = word::low(word::width_of(s), rhs);
    if b == 0 {
        return None;
    }
    match op {
        DivOp::Div => Some(a / b),
        DivOp::Rem if u64::count_ones(b) == 1 => Some(a % b),
        DivOp::Rem | DivOp::SignedDiv | DivOp::SignedRem => None,
    }
}

fn same_number(a: Option<u64>, b: Option<u64>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

impl Tables {
    fn value(&self, f: &Func, writers: &[u32; REGS], x: Operand) -> Option<u64> {
        let r = match x {
            Operand::Imm { bits } => return Some(bits),
            Operand::Reg { reg } => reg,
        };
        let cell = self.cells[r.id as usize % REGS];
        if cell.turn >= self.first {
            cell.number
        } else {
            number_above(f, writers, r)
        }
    }

    fn outcome(&self, f: &Func, writers: &[u32; REGS], test: Test) -> Option<bool> {
        match test {
            Test::Int { cond, w, lhs, rhs } => {
                let a = self.value(f, writers, lhs)?;
                Some(eval::compare(cond, w, a, self.value(f, writers, rhs)?))
            }
            Test::Float {
                cond,
                f: format,
                lhs,
                rhs,
            } => {
                let a = self.value(f, writers, reg(lhs))?;
                let b = self.value(f, writers, reg(rhs))?;
                Some(eval::compare_floats(cond, format, a, b))
            }
        }
    }

    fn address(&self, f: &Func, writers: &[u32; REGS], at: Addr) -> Option<u64> {
        let base = match at.base {
            Base::Area => AREA,
            Base::Reg { reg: from } => self.value(f, writers, reg(from))?,
        };
        let index = match at.index {
            Index::None => 0,
            Index::Scaled { reg: by, scale } => word::mul(
                self.value(f, writers, reg(by))?,
                factor(scale),
            ),
        };
        let disp = word::unsigned(at.disp as i64);
        Some(word::add(word::add(base, index), disp))
    }

    /// Forgets what the write may change, and gives its address.
    fn spoil(&mut self, f: &Func, writers: &[u32; REGS], at: Addr, len: u32) -> Option<u64> {
        let found = self.address(f, writers, at);
        match found {
            Some(start) => self.frame.spoil(start, len),
            None => self.frame.clear(),
        }
        found
    }

    fn write_memory(&mut self, f: &Func, writers: &[u32; REGS], inst: Inst) {
        match inst {
            Inst::Store { w, addr, src } => {
                let at = self.spoil(f, writers, addr, word::bytes(w));
                if let (Some(start), Some(bits)) = (at, self.value(f, writers, src)) {
                    if !self.is_aside {
                        self.frame.keep(w, start, bits);
                    }
                }
            }
            Inst::Copy { dst, len, .. } => {
                self.spoil(f, writers, dst, len);
            }
            Inst::Call { .. } | Inst::Bulk { .. } => self.frame.clear(),
            _ => {}
        }
    }

    /// What a line of two operands computes.
    fn of_two(&self, f: &Func, writers: &[u32; REGS], inst: Inst) -> Option<u64> {
        match inst {
            Inst::Bin {
                op,
                s,
                lhs,
                rhs,
                ..
            } => {
                let a = self.value(f, writers, lhs)?;
                Some(eval::bin(op, s, a, self.value(f, writers, rhs)?))
            }
            Inst::Div {
                op,
                s,
                lhs,
                rhs,
                ..
            } => {
                let a = self.value(f, writers, lhs)?;
                divided(op, s, a, self.value(f, writers, rhs)?)
            }
            Inst::FloatBin {
                op,
                f: format,
                lhs,
                rhs,
                ..
            } => {
                let a = self.value(f, writers, reg(lhs))?;
                floats::fold(op, format, a, self.value(f, writers, reg(rhs))?)
            }
            Inst::Select { test, yes, no, .. } => {
                let holds = self.outcome(f, writers, test)?;
                self.value(f, writers, if holds { yes } else { no })
            }
            _ => None,
        }
    }

    fn computed(&self, f: &Func, writers: &[u32; REGS], inst: Inst) -> Option<u64> {
        match inst {
            Inst::Move { src, .. } => self.value(f, writers, src),
            Inst::AssumeFits { src, .. } => self.value(f, writers, reg(src)),
            Inst::Un { op, s, src, .. } => Some(eval::un(op, s, self.value(f, writers, reg(src))?)),
            Inst::Zext { from, src, .. } => Some(word::low(
                from,
                self.value(f, writers, reg(src))?,
            )),
            Inst::Sext { from, to, src, .. } => {
                let wide = word::sign_extend(from, self.value(f, writers, reg(src))?);
                Some(word::low(word::width_of(to), wide))
            }
            Inst::Lea { addr, .. } => self.address(f, writers, addr),
            Inst::Load { w, addr, .. } => self.frame.load(w, self.address(f, writers, addr)?),
            Inst::Set { test, .. } => Some(self.outcome(f, writers, test)? as u64),
            _ => self.of_two(f, writers, inst),
        }
    }

    /// Where two ways of one turn write a phi register, it is a number only if they agree.
    fn write(&mut self, dst: Reg, found: Option<u64>) {
        let was = self.cells[dst.id as usize % REGS];
        let differs = was.turn == self.turn && !same_number(was.number, found);
        self.cells[dst.id as usize % REGS] = Cell {
            turn: self.turn,
            number: if differs { None } else { found },
        };
    }

    /// Whether the line divides by a register to which this loop gave a number.
    fn has_known_divisor(&self, inst: Inst) -> bool {
        let Inst::Div {
            rhs: Operand::Reg { reg: by },
            ..
        } = inst
        else {
            return false;
        };
        let cell = self.cells[by.id as usize % REGS];
        cell.turn >= self.first && cell.number.is_some()
    }

    /// The most turns of a loop that calls.
    fn most_calling(&self) -> u32 {
        if self.divides {
            MAX_DIVIDING_TRIPS
        } else {
            MAX_CALLING_TRIPS
        }
    }

    /// Returns the cost of the lines that are not folded.
    fn run_rows(&mut self, f: &Func, writers: &[u32; REGS], insts: Run) -> u32
        requires { Good f.now × Within_ insts f.now.ninsts }
    {
        let mut cost = 0u32;
        for row in insts.first..insts.first + insts.len {
            let inst = f.insts[row as usize];
            let found = self.computed(f, writers, inst);
            if let Written::One { dst } = edit::written_by(&inst) {
                self.write(dst, found);
            }
            self.write_memory(f, writers, inst);
            self.divides |= found.is_none() && self.has_known_divisor(inst);
            if let Inst::Call { .. } = inst {
                self.calls = true;
                cost = capped(cost, CALL_COST);
            } else if let None = found {
                cost = capped(cost, cost_of(&inst));
            }
        }
        cost
    }

    fn reach(&mut self, b: Label) {
        self.reached[b.id as usize % BLOCKS] = self.turn;
    }

    fn is_reached(&self, b: Label) -> bool {
        self.reached[b.id as usize % BLOCKS] == self.turn
    }

    fn run_switch(&mut self, f: &Func, key: Option<u64>, cases: Run, otherwise: Otherwise) -> u32
        requires { Good f.now × Within_ cases f.now.ncases }
    {
        for k in cases.first..cases.first + cases.len {
            let case = f.cases[k as usize];
            if same_number(key, Some(case.key)) {
                self.decides = true;
                self.reach(case.to);
                return 0;
            }
            if let None = key {
                self.reach(case.to);
            }
        }
        if let Otherwise::Goto { to } = otherwise {
            self.reach(to);
        }
        self.decides |= key.is_some();
        match key {
            Some(_) => 0,
            None => SWITCH_COST,
        }
    }

    fn run_branch(&mut self, holds: Option<bool>, yes: Label, no: Label) -> u32 {
        let Some(taken) = holds else {
            self.reach(yes);
            self.reach(no);
            return BRANCH_COST;
        };
        self.decides = true;
        self.reach(if taken { yes } else { no });
        0
    }

    /// Returns the cost of what is left of the block.
    fn run_block(&mut self, f: &Func, writers: &[u32; REGS], b: Label) -> u32
        requires { Good f.now × (b.id < f.now.nblocks) }
    {
        let block = f.blocks[b.id as usize];
        let cost = self.run_rows(f, writers, block.insts);
        let end = match block.term {
            Term::Jump { to } => {
                self.reach(to);
                0
            }
            Term::Branch { test, yes, no } => {
                let holds = self.outcome(f, writers, test);
                self.run_branch(holds, yes, no)
            }
            Term::Switch {
                on,
                cases,
                otherwise,
            } => {
                let key = self.value(f, writers, reg(on));
                self.run_switch(f, key, cases, otherwise)
            }
            Term::Return { .. } | Term::Stuck => 0,
        };
        capped(cost, end)
    }

    /// Whether this turn has reached a block after the one at `k`, or the head again.
    fn reaches_past(&self, members: &[Label; MEMBERS], blocks: Run, k: u32) -> bool
        requires { Within_ blocks MEMBERS × (k < blocks.len) }
    {
        for later in k + 1..blocks.len {
            if self.is_reached(members[(blocks.first + later) as usize]) {
                return true;
            }
        }
        self.is_reached(members[blocks.first as usize])
    }

    /// Runs the blocks that this turn reaches, in order, and returns their cost.
    fn run_turn(
        &mut self,
        f: &Func,
        writers: &[u32; REGS],
        members: &[Label; MEMBERS],
        blocks: Run,
    ) -> u32
        requires { Good f.now × Listed f.now members.now blocks }
    {
        self.turn = word::add(self.turn, 1);
        self.decides = false;
        let mut cost = 0;
        for k in 0..blocks.len {
            let b = members[(blocks.first + k) as usize];
            if k == 0 || self.is_reached(b) {
                self.is_aside = self.reaches_past(members, blocks, k);
                cost = capped(cost, self.run_block(f, writers, b));
            }
        }
        cost
    }
}

/// The lines and edges of the blocks.
fn rows_of(f: &Func, members: &[Label; MEMBERS], blocks: Run) -> u64
    requires { Good f.now × Listed f.now members.now blocks }
{
    let mut rows = 0;
    for k in 0..blocks.len {
        let b = members[(blocks.first + k) as usize];
        let block = &f.blocks[b.id as usize];
        rows = word::add(rows, block.insts.len as u64 + edges(&block.term) as u64);
    }
    rows
}

/// A loop to run: its blocks, with the head first, and the block that enters it.
#[derive(Clone, Copy)]
pub struct Trial {
    pub entry: Label,
    /// The one block that leads to the entry.
    pub above: Option<Label>,
    pub blocks: Run,
    /// The most that all turns may cost.
    pub most: u32,
}

/// How many turns the loop takes, if they are few and cheap enough.
pub fn turns(
    f: &Func,
    writers: &[u32; REGS],
    members: &[Label; MEMBERS],
    t: &mut Tables,
    trial: Trial,
) -> Option<u32>
    requires {
        Good f.now × Listed f.now members.now trial.blocks × (trial.entry.id < f.now.nblocks)
    }
{
    t.turn = word::add(t.turn, 1);
    t.first = t.turn;
    t.frame.clear();
    t.is_aside = false;
    if let Some(above) = trial.above {
        if (above.id as usize) < f.nblocks {
            t.run_rows(f, writers, f.blocks[above.id as usize].insts);
        }
    }
    t.run_rows(f, writers, f.blocks[trial.entry.id as usize].insts);
    t.calls = false;
    t.divides = false;
    let head = members[trial.blocks.first as usize];
    let rows = rows_of(f, members, trial.blocks);
    let mut cost = 0;
    for n in 1..MAX_TRIPS + 1 {
        cost = capped(cost, t.run_turn(f, writers, members, trial.blocks));
        if cost > trial.most || word::mul(rows, n as u64) > MAX_ROWS as u64 {
            return None;
        }
        if t.calls && n > t.most_calling() {
            return None;
        }
        if !t.is_reached(head) {
            return Some(n);
        }
        // What two turns leave open, later ones seldom decide.
        if n > 1 && !t.decides {
            return None;
        }
    }
    None
}
