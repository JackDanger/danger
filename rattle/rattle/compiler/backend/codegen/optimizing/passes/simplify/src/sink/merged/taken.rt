// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a new line gives a register the number that it holds, or a store the bytes that it had.

ghost { from Rattle.mid.specs.TheConstants use INSTS, REGS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost {
  from Rattle.simplify.specs.Checks.Sharing use
    HalvesOf, InRegs, Joins, RaisedIn, Ready as Ready_, ShiftedTo, StoresPart, TakesHere
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::sink::merged::claims::Here;
use crate::sink::merged::facts::{Fact, lanes_of};
use crate::sink::merged::shares::{dropped, joined, picked, raised};
use mid::{Func, Inst, LaneOp, Operand, Reg};
use mid_func::operand::{imm, reg, same, same_addr};
use mid_func::regs::Regs;
use support::word;

impl Here<'_> {
    /// The fact of the word that `shifted` holds from the part's lane up.
    fn shifted_to(&self, shifted: Reg, part: Operand, list: &mut Regs) -> Option<Fact>
        requires { Ready_ self.now × (shifted.id < REGS) × Room_ list.old }
        ensures { Room_ list.new × IfSome result (ShiftedTo self.now shifted part) }
    {
        let (word, rhs) = dropped(self.line_of(reg(shifted), list)?)?;
        let it = self.fact_of(word)?;
        for k in 0..lanes_of(it.w) {
            let by = k as u64 * word::bits(it.w) as u64;
            if same(rhs, imm(by)) && same(it.parts[k], part) {
                return Some(it);
            }
        }
        None
    }

    /// The low fact of the word, if it is of the part.
    pub fn low_as(&self, word: Reg, part: Operand) -> Option<Fact>
        requires { Ready_ self.now × (word.id < REGS) }
        ensures { IfSome result (ShiftedTo self.now word part) }
    {
        let it = self.low_fact_of(word)?;
        if !same(it.first(), part) {
            return None;
        }
        Some(it)
    }

    /// A fact by which the low bits of `src` are those of the part.
    fn holding(&self, src: Reg, part: Operand, list: &mut Regs) -> Option<Fact>
        requires { Ready_ self.now × (src.id < REGS) × Room_ list.old }
        ensures { Room_ list.new × IfSome result (ShiftedTo self.now src part) }
    {
        if let Some(it) = self.low_as(src, part) {
            return Some(it);
        }
        self.shifted_to(src, part, list)
    }

    fn raised_in(&self, a: Operand, list: &mut Regs) -> Option<Operand>
        requires { Ready_ self.now × InRegs a × Room_ list.old }
        ensures { Room_ list.new × IfSome result (RaisedIn self.now a) }
    {
        raised(self.line_of(a, list)?)
    }

    /// The numbers that are the low and the high half of the register's word.
    fn halves_of(&self, whole: Reg, list: &mut Regs) -> Option<(Operand, Operand)>
        requires { Ready_ self.now × (whole.id < REGS) × Room_ list.old }
        ensures { Room_ list.new × IfSome result (HalvesOf self.now whole) }
    {
        let (x, y) = joined(self.line_of(reg(whole), list)?)?;
        if let Some(high) = self.raised_in(y, list) {
            return Some((x, high));
        }
        let high = self.raised_in(x, list)?;
        Some((y, high))
    }

    fn joins(&self, whole: Reg, src: Operand, list: &mut Regs) -> bool
        requires { Ready_ self.now × (whole.id < REGS) × InRegs src × Room_ list.old }
        ensures { Room_ list.new × (T result → Joins self.now whole src) }
    {
        let Some(line) = self.line_of(src, list) else {
            return false;
        };
        let Some(((low, high), from)) = picked(line) else {
            return false;
        };
        let Some((a, b)) = self.halves_of(whole, list) else {
            return false;
        };
        self.lends(from, low, a, true, list) && self.lends(from, high, b, false, list)
    }

    pub fn takes(&self, list: &mut Regs) -> bool
        requires { Ready_ self.now × (self.now.at.row < self.now.g.now.ninsts) × Room_ list.old }
        ensures { Room_ list.new × (T result → TakesHere self.now) }
    {
        let inst = self.g.insts[self.at.row];
        match inst {
            Inst::Move { dst, src } => self.joins(dst, src, list),
            Inst::Zext { from, dst, src } => match self.holding(src, reg(dst), list) {
                Some(it) => it.exact && it.w == from,
                None => false,
            },
            Inst::Lanes {
                op: LaneOp::Pick { low, high },
                dst,
                lhs,
                rhs,
                ..
            } => {
                self.lends((lhs, rhs), low, reg(dst), true, list)
                    && self.lends((lhs, rhs), high, imm(0), false, list)
            }
            _ => false,
        }
    }

    /// Whether the row stores the number of the source's row `x` from its word.
    pub fn stores_part(&self, f: &Func, x: usize, list: &mut Regs) -> bool
        requires {
            Ready_ self.now × (self.now.at.row < self.now.g.now.ninsts) × (x < INSTS) × Room_ list.old
        }
        ensures { Room_ list.new × (T result → StoresPart self.now f.now x) }
    {
        let (old, new) = (f.insts[x], self.g.insts[self.at.row]);
        let Inst::Store { w, addr, src } = old else {
            return false;
        };
        let Inst::Store {
            w: also,
            addr: to,
            src: Operand::Reg { reg: shifted },
        } = new
        else {
            return false;
        };
        if w != also || !same_addr(addr, to) {
            return false;
        }
        match self.holding(shifted, src, list) {
            Some(it) => it.w == w,
            None => false,
        }
    }
}
