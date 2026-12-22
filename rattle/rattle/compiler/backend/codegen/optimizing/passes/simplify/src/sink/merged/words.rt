// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a new line gives a word the lanes that its fact names.

ghost { from Rattle.lanes_theory.specs.Lane use per };
ghost { from Rattle.mid.types use LaneOp };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost {
  from Rattle.simplify.specs.Checks.Sharing use
    AllAre, BothFill, CountFills, CountsFill, Fits, HalvesFill, HasPart, InRegs, IsPair, IsSmall,
    LaneIs, LanesFill, Lent, LoadsFill, MakesHere, MoveFills, MovesFill, OfFour, PairFills,
    PicksSmall, Ready as Ready_, SideOf, TurnOf, Within as Within_
};
ghost { from Rattle.simplify.specs.Variants use a_binop_or };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::sink::merged::claims::Here;
use crate::sink::merged::facts::{Fact, lanes_of};
use crate::sink::merged::shares::{
    Lane, commutes, gives_small, halved, is_past, lane_of, loaded, lowered, shifted_down,
    shifted_up, with_number,
};
use machine::Width;
use mid::{Addr, BinOp, Inst, LaneOp, Operand, VectorOp};
use mid_func::lanes;
use mid_func::operand::{reg, same};
use mid_func::regs::Regs;
use support::word;

/// An operand of a line on lanes, with what is known of its lanes.
#[derive(Clone, Copy)]
pub enum Side {
    Number(u64),
    Word(Fact),
}

fn lane_of_number(bits: u64, w: Width, k: usize) -> u64
    requires { k < per w }
    ensures { LaneIs w bits k result }
{
    word::low(w, bits >> (k as u32 * word::bits(w)))
}

/// Whether lane `k` of the side is the operand, cut to the width.
fn has(side: &Side, w: Width, k: usize, a: Operand) -> bool
    requires { (k < per w) }
    ensures { T result → HasPart side.now w k a }
{
    match side {
        Side::Number(all) => match a {
            Operand::Imm { bits } => lane_of_number(*all, w, k) == word::low(w, bits),
            Operand::Reg { .. } => false,
        },
        Side::Word(fact) => same(fact.parts[k], a),
    }
}

/// Whether the operand fits the width, if the side has it.
fn is_small(side: &Side, w: Width, k: usize, a: Operand) -> bool
    requires { (k < per w) }
    ensures { T result → IsSmall side.now w a }
{
    if let Operand::Imm { bits } = a {
        return bits <= word::mask(w);
    }
    match side {
        Side::Number(_) => false,
        Side::Word(fact) => fact.exact && same(fact.parts[k], a),
    }
}

fn has_both(x: &Side, y: &Side, w: Width, k: usize, a: Operand, b: Operand) -> bool
    requires { k < per w }
    ensures { T result → HasPart x.now w k a × HasPart y.now w k b }
{
    has(x, w, k, a) && has(y, w, k, b)
}

/// Whether the line chooses between two numbers that fit the width.
fn picks_small(op: LaneOp, x: &Side, y: &Side, w: Width, k: usize, of: (Operand, Operand)) -> bool
    requires { k < per w }
    ensures { T result → PicksSmall op x.now y.now w of.0 of.1 }
{
    let LaneOp::Choose { .. } = op else {
        return false;
    };
    is_small(x, w, k, of.0) && is_small(y, w, k, of.1)
}

fn is_pair(op: LaneOp, x: &Side, y: &Side, w: Width, k: usize, of: (Operand, Operand)) -> bool
    requires { k < per w }
    ensures { T result → IsPair op x.now y.now w k of.0 of.1 }
{
    if has_both(x, y, w, k, of.0, of.1) {
        return true;
    }
    commutes(op) && has_both(x, y, w, k, of.1, of.0)
}

fn all_are(it: &Fact, a: Operand) -> bool
    ensures { T result → AllAre it.now a (per it.now.w) }
{
    for k in 0..lanes_of(it.w) {
        if !same(it.parts[k], a) {
            return false;
        }
    }
    true
}

fn pair_holds(it: &Fact, k: usize, line: Inst, op: LaneOp, x: &Side, y: &Side) -> bool
    requires { k < per it.now.w }
    ensures { T result → PairFills it.now k line op x.now y.now }
{
    let Lane::Both(own, a, b) = lane_of(line, it.w) else {
        return false;
    };
    if !lanes::same(own, op) || !is_pair(op, x, y, it.w, k, (a, b)) {
        return false;
    }
    if !it.exact {
        return true;
    }
    if gives_small(line, it.w) {
        return true;
    }
    picks_small(op, x, y, it.w, k, (a, b))
}

fn count_holds(it: &Fact, k: usize, line: Inst, on: VectorOp, by: u64, x: &Side) -> bool
    requires { k < per it.now.w }
    ensures { T result → CountFills it.now k line on by x.now }
{
    let Lane::Count(op, a, count) = lane_of(line, it.w) else {
        return false;
    };
    if !lanes::same(LaneOp::Vector { op }, LaneOp::Vector { op: on }) || count != by {
        return false;
    }
    if !has(x, it.w, k, a) {
        return false;
    }
    if !it.exact {
        return true;
    }
    gives_small(line, it.w)
}

fn move_fills(it: &Fact, k: usize, line: Inst, x: &Side) -> bool
    requires { k < per it.now.w }
    ensures { T result → MoveFills it.now k line x.now }
{
    let Lane::Move(a) = lane_of(line, it.w) else {
        return false;
    };
    if !has(x, it.w, k, a) {
        return false;
    }
    if !it.exact {
        return true;
    }
    if gives_small(line, it.w) {
        return true;
    }
    is_small(x, it.w, k, a)
}

fn of_four(lhs: Operand, rhs: Operand, nth: u8) -> (Operand, usize)
    requires { nth < 4 }
    ensures { OfFour lhs rhs nth result }
{
    if nth < 2 {
        (lhs, nth as usize)
    } else {
        (rhs, nth as usize - 2)
    }
}

impl Here<'_> {
    fn side_of(&self, x: Operand, w: Width) -> Option<Side>
        requires { Ready_ self.now × InRegs x }
        ensures { IfSome result (SideOf self.now x w) }
    {
        match x {
            Operand::Imm { bits } => Some(Side::Number(bits)),
            Operand::Reg { reg } => {
                let fact = self.fact_of(reg)?;
                if fact.w == w {
                    Some(Side::Word(fact))
                } else {
                    None
                }
            }
        }
    }

    fn both_hold(&self, it: &Fact, op: LaneOp, x: &Side, y: &Side, list: &mut Regs) -> bool
        requires { Ready_ self.now × Fits it.now self.now.at.n × Room_ list.old }
        ensures { Room_ list.new × (T result → BothFill self.now it.now op x.now y.now 8) }
    {
        for k in 0..lanes_of(it.w) {
            let Some(line) = self.line_of(it.parts[k], list) else {
                return false;
            };
            if !pair_holds(it, k, line, op, x, y) {
                return false;
            }
        }
        true
    }

    fn counts_hold(&self, it: &Fact, on: VectorOp, by: u64, x: &Side, list: &mut Regs) -> bool
        requires { Ready_ self.now × Fits it.now self.now.at.n × Room_ list.old }
        ensures { Room_ list.new × (T result → CountsFill self.now it.now on by x.now 8) }
    {
        for k in 0..lanes_of(it.w) {
            let Some(line) = self.line_of(it.parts[k], list) else {
                return false;
            };
            if !count_holds(it, k, line, on, by, x) {
                return false;
            }
        }
        true
    }

    fn moves_hold(&self, it: &Fact, x: &Side, list: &mut Regs) -> bool
        requires { Ready_ self.now × Fits it.now self.now.at.n × Room_ list.old }
        ensures { Room_ list.new × (T result → MovesFill self.now it.now x.now 8) }
    {
        for k in 0..lanes_of(it.w) {
            let Some(line) = self.line_of(it.parts[k], list) else {
                return false;
            };
            if !move_fills(it, k, line, x) {
                return false;
            }
        }
        true
    }

    fn loads_hold(&self, it: &Fact, first: Addr, list: &mut Regs) -> bool
        requires { Ready_ self.now × Fits it.now self.now.at.n × Room_ list.old }
        ensures { Room_ list.new × (T result → LoadsFill self.now it.now first 8) }
    {
        for k in 0..lanes_of(it.w) {
            let Some(line) = self.line_of(it.parts[k], list) else {
                return false;
            };
            let Some((w, addr)) = loaded(line) else {
                return false;
            };
            if w != it.w || !is_past(first, addr, k as u64 * word::bytes(w) as u64) {
                return false;
            }
        }
        true
    }

    fn halves_hold(&self, it: &Fact, of: Operand, list: &mut Regs) -> bool
        requires { Ready_ self.now × Fits it.now self.now.at.n × Room_ list.old }
        ensures { Room_ list.new × (T result → HalvesFill self.now it.now of) }
    {
        let Width::W32 = it.w else {
            return false;
        };
        let Some(low) = self.line_of(it.parts[0], list) else {
            return false;
        };
        let Some(high) = self.line_of(it.parts[1], list) else {
            return false;
        };
        let (Some(cut), Some(shifted)) = (halved(low), lowered(high)) else {
            return false;
        };
        same(reg(cut), of) && same(shifted, of)
    }

    fn is_half(&self, part: Operand, list: &mut Regs) -> bool
        requires { Ready_ self.now × InRegs part × Room_ list.old }
        ensures { Room_ list.new × (T result → Within_ self.now part) }
    {
        if let Operand::Imm { bits } = part {
            return bits <= 0xffff_ffff;
        }
        match self.line_of(part, list) {
            Some(line) => gives_small(line, Width::W32),
            None => false,
        }
    }

    /// Whether lane `nth` of the four of two words is the part.
    pub fn lends(
        &self,
        from: (Operand, Operand),
        nth: u8,
        part: Operand,
        exact: bool,
        list: &mut Regs,
    ) -> bool
        requires { Ready_ self.now × InRegs from.0 × InRegs from.1 × InRegs part × Room_ list.old }
        ensures { Room_ list.new × (T result → Lent self.now from.0 from.1 nth part exact) }
    {
        if nth >= 4 {
            return false;
        }
        let (word, k) = of_four(from.0, from.1, nth);
        if k == 0 && same(word, part) {
            if !exact {
                return true;
            }
            return self.is_half(part, list);
        }
        let Some(side) = self.side_of(word, Width::W32) else {
            return false;
        };
        if !has(&side, Width::W32, k, part) {
            return false;
        }
        if !exact {
            return true;
        }
        is_small(&side, Width::W32, k, part)
    }

    /// The word that the two shifts turn, and by how much.
    fn turned(&self, up: Operand, down: Operand, list: &mut Regs) -> Option<(Operand, u64)>
        requires { Ready_ self.now × InRegs up × InRegs down × Room_ list.old }
        ensures { Room_ list.new × IfSome result (TurnOf self.now up down) }
    {
        let (lhs, bits) = shifted_up(self.line_of(up, list)?)?;
        let (other, rest) = shifted_down(self.line_of(down, list)?)?;
        if bits > 0 && bits < 32 && rest == 32 - bits && same(lhs, other) {
            Some((lhs, bits))
        } else {
            None
        }
    }

    fn picks_hold(
        &self,
        it: &Fact,
        nth: (u8, u8),
        from: (Operand, Operand),
        list: &mut Regs,
    ) -> bool
        requires {
            Ready_ self.now
            × Fits it.now self.now.at.n
            × InRegs from.0
            × InRegs from.1
            × Room_ list.old
        }
        ensures {
            Room_ list.new
            × (T result → LanesFill self.now it.now (LaneOp.Pick nth.0 nth.1) from.0 from.1)
        }
    {
        let Width::W32 = it.w else {
            return false;
        };
        self.lends(from, nth.0, it.parts[0], it.exact, list)
            && self.lends(from, nth.1, it.parts[1], it.exact, list)
    }

    fn turns_hold(&self, it: &Fact, up: Operand, down: Operand, list: &mut Regs) -> bool
        requires {
            Ready_ self.now × Fits it.now self.now.at.n × InRegs up × InRegs down × Room_ list.old
        }
        ensures {
            Room_ list.new × (T result → LanesFill self.now it.now (LaneOp.Each a_binop_or) up down)
        }
    {
        let Width::W32 = it.w else {
            return false;
        };
        let Some((of, by)) = self.turned(up, down, list) else {
            return false;
        };
        let Some(x) = self.side_of(of, it.w) else {
            return false;
        };
        self.counts_hold(it, VectorOp::Rol, by, &x, list)
    }

    fn lanes_hold(&self, it: &Fact, op: LaneOp, a: Operand, b: Operand, list: &mut Regs) -> bool
        requires {
            Ready_ self.now × Fits it.now self.now.at.n × InRegs a × InRegs b × Room_ list.old
        }
        ensures { Room_ list.new × (T result → LanesFill self.now it.now op a b) }
    {
        if let LaneOp::Pick { low, high } = op {
            return self.picks_hold(it, (low, high), (a, b), list);
        }
        if let LaneOp::Each { op: BinOp::Or } = op {
            if self.turns_hold(it, a, b, list) {
                return true;
            }
        }
        let Some(x) = self.side_of(a, it.w) else {
            return false;
        };
        if let (LaneOp::Vector { op }, Operand::Imm { bits }) = (op, b) {
            return self.counts_hold(it, op, bits, &x, list);
        }
        let Some(y) = self.side_of(b, it.w) else {
            return false;
        };
        self.both_hold(it, op, &x, &y, list)
    }

    /// Whether the word is the parts' one number, cut to a lane, times a 1 in each lane.
    fn spread_holds(&self, it: &Fact, of: Operand, list: &mut Regs) -> bool
        requires { Ready_ self.now × InRegs of × Room_ list.old }
        ensures { Room_ list.new × (T result → HalvesFill self.now it.now of) }
    {
        if it.exact {
            return false;
        }
        let Some(product) = self.line_of(of, list) else {
            return false;
        };
        let Some(low) = with_number(product, BinOp::Mul, lanes::units(it.w)) else {
            return false;
        };
        let Some(cut) = self.line_of(low, list) else {
            return false;
        };
        let Some(number) = with_number(cut, BinOp::And, word::mask(it.w)) else {
            return false;
        };
        all_are(it, number)
    }

    fn move_holds(&self, it: &Fact, src: Operand, list: &mut Regs) -> bool
        requires { Ready_ self.now × Fits it.now self.now.at.n × InRegs src × Room_ list.old }
        ensures { Room_ list.new × (T result → HalvesFill self.now it.now src) }
    {
        if self.halves_hold(it, src, list) {
            return true;
        }
        if self.spread_holds(it, src, list) {
            return true;
        }
        match self.side_of(src, it.w) {
            Some(x) => self.moves_hold(it, &x, list),
            None => false,
        }
    }

    /// Whether the row makes the fact of that number.
    pub fn makes_word(&self, nth: usize, list: &mut Regs) -> bool
        requires { Ready_ self.now × (self.now.at.row < self.now.g.now.ninsts) × Room_ list.old }
        ensures { Room_ list.new × (T result → MakesHere self.now nth) }
    {
        let Some(it) = self.plan.fact(nth, self.at.n) else {
            return false;
        };
        if it.is_low {
            return self.makes_low(nth, &it, list);
        }
        let inst = self.g.insts[self.at.row];
        match inst {
            Inst::Lanes {
                op,
                w,
                dst,
                lhs,
                rhs,
            } => {
                if dst.id != it.word.id || w != it.w {
                    return false;
                }
                self.lanes_hold(&it, op, lhs, rhs, list)
            }
            Inst::Load {
                w: Width::W64,
                dst,
                addr,
            } => dst.id == it.word.id && self.loads_hold(&it, addr, list),
            Inst::Move { dst, src } => dst.id == it.word.id && self.move_holds(&it, src, list),
            _ => false,
        }
    }
}
