// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a new line gives a word the low bits that its fact names.

ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost {
  from Rattle.simplify.specs.Checks.Sharing use
    FactAt, Fits, GivesSmall, InRegs, LowFills, LowLends, LowSum, MakesHere, NumberLends,
    Ready as Ready_
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::sink::merged::claims::Here;
use crate::sink::merged::facts::Fact;
use crate::sink::merged::shares::{Lane, covers, cuts, gives_small, lane_of};
use machine::{Size, Width};
use mid::{BinOp, Inst, LaneOp, Operand};
use mid_func::lanes;
use mid_func::operand::same;
use mid_func::regs::Regs;
use support::word;

impl Here<'_> {
    /// Whether the low bits of `x` are those of `a`. The answer says whether `a` is known to fit.
    fn lends_low(&self, x: Operand, a: Operand, w: Width) -> Option<bool>
        requires { Ready_ self.now × InRegs x }
        ensures { IfSome result (LowLends self.now x a w) }
    {
        let Operand::Reg { reg } = x else {
            return number_lends(x, a, w);
        };
        if same(x, a) {
            return Some(false);
        }
        let it = self.low_as(reg, a)?;
        if it.w != w {
            return None;
        }
        Some(it.exact)
    }

    fn moves_low(&self, it: &Fact, src: Operand, list: &mut Regs) -> bool
        requires { Ready_ self.now × Fits it.now self.now.at.n × InRegs src × Room_ list.old }
        ensures { Room_ list.new × (T result → LowFills self.now it.now src) }
    {
        let part = it.first();
        let Some(line) = self.line_of(part, list) else {
            return false;
        };
        let fits = fits_if_exact(it, line);
        if same(src, part) {
            return fits;
        }
        let Lane::Move(a) = lane_of(line, it.w) else {
            return false;
        };
        let Some(small) = self.lends_low(src, a, it.w) else {
            return false;
        };
        if fits {
            return true;
        }
        small
    }

    fn works_low(
        &self,
        it: &Fact,
        op: BinOp,
        s: Size,
        x: Operand,
        y: Operand,
        list: &mut Regs,
    ) -> bool
        requires {
            Ready_ self.now × Fits it.now self.now.at.n × InRegs x × InRegs y × Room_ list.old
        }
        ensures { Room_ list.new × (T result → LowSum self.now it.now op s x y) }
    {
        let Some(line) = self.line_of(it.first(), list) else {
            return false;
        };
        let Lane::Both(own, a, b) = lane_of(line, it.w) else {
            return false;
        };
        if !lanes::same(own, LaneOp::Each { op }) {
            return false;
        }
        if !cuts(op) {
            return false;
        }
        if !covers(s, it.w) {
            return false;
        }
        let Some(_) = self.lends_low(x, a, it.w) else {
            return false;
        };
        let Some(_) = self.lends_low(y, b, it.w) else {
            return false;
        };
        fits_if_exact(it, line)
    }

    pub fn makes_low(&self, nth: usize, it: &Fact, list: &mut Regs) -> bool
        requires {
            Ready_ self.now
            × (self.now.at.row < self.now.g.now.ninsts)
            × FactAt self.now.plan.now nth self.now.at.n it.now
            × T it.now.is_low
            × Room_ list.old
        }
        ensures { Room_ list.new × (T result → MakesHere self.now nth) }
    {
        let inst = self.g.insts[self.at.row];
        if let Inst::Move { dst, src } = inst {
            if dst.id != it.word.id {
                return false;
            }
            return self.moves_low(it, src, list);
        }
        let Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        } = inst
        else {
            return false;
        };
        if dst.id != it.word.id {
            return false;
        }
        self.works_low(it, op, s, lhs, rhs, list)
    }
}

fn number_lends(x: Operand, a: Operand, w: Width) -> Option<bool>
    ensures { IfSome result (NumberLends x a w) }
{
    if !same(x, a) {
        return None;
    }
    let Operand::Imm { bits } = a else {
        return None;
    };
    Some(bits <= word::mask(w))
}

fn fits_if_exact(it: &Fact, line: Inst) -> bool
    ensures { T result → T it.now.exact → GivesSmall line it.now.w }
{
    if !it.exact {
        return true;
    }
    gives_small(line, it.w)
}
