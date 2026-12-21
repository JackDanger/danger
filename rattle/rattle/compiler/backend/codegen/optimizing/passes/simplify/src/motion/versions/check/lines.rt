// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lines of a block, against the source's.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.mid.types use BinOp, Inst, Operand };
ghost { from Rattle.simplify.specs.Variants use a_inst_bin };
ghost {
  from Rattle.simplify.specs.Checks.Versions use
    Added, Fits, Idle, Inside, Later, Loaded, Moved as Moved_, Passed as Passed_, Stops, Takes,
    TakesAt, Walked
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::motion::versions::check::Sides;
use crate::motion::versions::check::alike::are_same;
use crate::motion::versions::check::facts::Alive;
use crate::motion::versions::plan::Fact;
use check_reshape::equal;
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Inst, Operand, Reg};
use mid_func::operand::{imm, same};
use support::word;

/// The register that takes the low bits of the operand, if that is what the line does.
fn taker(inst: &Inst, w: Width, value: Operand) -> Option<Reg>
    ensures { Takes inst.now w value result }
{
    match (*inst, value) {
        (Inst::Zext { from, dst, src }, Operand::Reg { reg }) if from == w && src.id == reg.id => {
            Some(dst)
        }
        (Inst::Move { dst, src }, Operand::Imm { bits }) if same(src, imm(word::low(w, bits))) => {
            Some(dst)
        }
        _ => None,
    }
}

/// The same of a row below `stop`, if the register is new.
fn new_taker(s: &Sides, row: usize, stop: usize, w: Width, value: Operand) -> Option<Reg>
    requires { Later s.now × Stops s.now stop }
    ensures { TakesAt s.now row stop w value result }
{
    if row >= stop {
        return None;
    }
    let by = taker(&s.target.insts[row], w, value)?;
    if (by.id as usize) < s.source.nregs {
        return None;
    }
    Some(by)
}

/// The register that the line moves to `to`.
fn moved_from(inst: &Inst, to: Reg) -> Option<Reg>
    ensures { IfSome result λ by. inst.now ≡ Inst.Move to (Operand.Reg by) }
{
    match *inst {
        Inst::Move {
            dst,
            src: Operand::Reg { reg },
        } if dst.id == to.id => Some(reg),
        _ => None,
    }
}

/// Whether both rows move to one register, from two that hold the same.
fn moves_same(s: &Sides, alive: &Alive, x: usize, y: usize) -> bool
    requires { Fits alive.now × (x < INSTS) × (y < INSTS) }
    ensures { T result → Moved_ s.now alive.now x y }
{
    let line = s.source.insts[x];
    let Inst::Move {
        dst,
        src: Operand::Reg { reg },
    } = line
    else {
        return false;
    };
    let Some(by) = moved_from(&s.target.insts[y], dst) else {
        return false;
    };
    if by.id == reg.id {
        return false;
    }
    are_same(alive, s.plan, reg, by)
}

/// Takes row `x` of the source and what stands for it from row `y` of the target on. Returns the
/// row after that.
fn pass(s: &Sides, alive: &mut Alive, x: usize, y: usize, stop: usize) -> Option<usize>
    requires {
        Later s.now × Fits alive.old × (x < s.now.source.now.ninsts) × (y < stop) × Stops s.now stop
    }
    ensures { Fits alive.new × Passed_ s.now alive.old alive.new x y stop result }
{
    let inst = &s.source.insts[x];
    if let Inst::Load { w, dst, addr } = *inst {
        if let Some(by) = moved_from(&s.target.insts[y], dst) {
            if !alive.finds(s.plan, Fact::Held { w, at: addr, by }) {
                return None;
            }
            *alive = alive.step(s.plan, inst);
            return Some(y + 1);
        }
    }
    if moves_same(s, alive, x, y) {
        *alive = alive.step(s.plan, inst);
        return Some(y + 1);
    }
    if !equal::inst(s.source, s.target, x, y) {
        return None;
    }
    if let Inst::Call { results, .. } = *inst {
        *alive = alive.past_call(s.plan, s.source, results);
        return Some(y + 1);
    }
    *alive = alive.step(s.plan, inst);
    if let Inst::Store { w, addr, src } = *inst {
        if let Some(by) = new_taker(s, y + 1, stop, w, src) {
            *alive = alive.renewed(s.plan, w, addr, by);
            return Some(y + 2);
        }
    }
    Some(y + 1)
}

/// Whether the row does nothing, or loads what its register holds.
fn is_idle(s: &Sides, alive: &Alive, x: usize) -> bool
    requires { Later s.now × Fits alive.now × (x < s.now.source.now.ninsts) }
    ensures { T result → Idle s.now alive.now x }
{
    match s.source.insts[x] {
        Inst::Nop => true,
        Inst::Load { w, dst, addr } => alive.finds(
            s.plan,
            Fact::Held {
                w,
                at: addr,
                by: dst,
            },
        ),
        _ => false,
    }
}

/// Takes the target's rows up to `stop`. Returns the row of the source's block that is next.
pub fn both(s: &Sides, alive: &mut Alive, block: Label, row: u32, stop: usize) -> Option<u32>
    requires { Later s.now × Fits alive.old × Inside s.now block row × Stops s.now stop }
    ensures { Fits alive.new × Walked s.now alive.old alive.new block row stop result }
{
    let insts = s.source.blocks[block.id as usize].insts;
    let mut x = row;
    let mut y = s.target.blocks[s.block].insts.first as usize;
    while x < insts.first + insts.len {
        if !is_idle(s, alive, x as usize) {
            if y >= stop {
                break;
            }
            y = pass(s, alive, x as usize, y, stop)?;
        }
        x += 1;
    }
    if y == stop { Some(x) } else { None }
}

fn is_difference(inst: &Inst, dst: Reg, lhs: Operand, rhs: Operand) -> bool
    ensures { T result → inst.now ≡ a_inst_bin BinOp.Sub Size.S64 dst lhs rhs }
{
    match *inst {
        Inst::Bin {
            op: BinOp::Sub,
            s: Size::S64,
            dst: to,
            lhs: a,
            rhs: b,
        } => to.id == dst.id && same(a, lhs) && same(b, rhs),
        _ => false,
    }
}

/// Whether the row gives a new register a word that may be read, or a difference.
fn is_added(s: &Sides, alive: &Alive, y: usize, stop: usize) -> bool
    requires { Later s.now × Fits alive.now × Stops s.now stop × (y < stop) }
    ensures { T result → Added s.now alive.now y }
{
    let inst = &s.target.insts[y];
    match *inst {
        Inst::Load { w, dst, addr } if dst.id as usize >= s.source.nregs => {
            alive.finds(s.plan, Fact::Readable { w, at: addr })
        }
        Inst::Bin { dst, lhs, rhs, .. } if is_difference(inst, dst, lhs, rhs) => {
            dst.id as usize >= s.source.nregs
        }
        _ => false,
    }
}

/// Whether the rows up to `stop` only write new registers.
pub fn adds(s: &Sides, alive: &mut Alive, stop: usize) -> bool
    requires { Later s.now × Fits alive.old × Stops s.now stop }
    ensures { Fits alive.new × (T result → Loaded s.now alive.old alive.new stop) }
{
    for y in s.target.blocks[s.block].insts.first as usize..stop {
        if !is_added(s, alive, y, stop) {
            return false;
        }
        *alive = alive.step(s.plan, &s.target.insts[y]);
    }
    true
}
