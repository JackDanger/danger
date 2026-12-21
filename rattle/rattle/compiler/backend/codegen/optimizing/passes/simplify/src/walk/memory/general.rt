// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word that is loaded into a vector register and then only moved to general ones, as by
//! `u64::from_le_bytes` of a `u8x8`. A load into a general register saves the move and its wait.

ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.simplify.specs.Rules.Addressing use AddrLive, AddrPremise };
ghost { from Rattle.simplify.specs.Variants use a_inst_load };
ghost { from Rattle.simplify.specs.Walk.Told use Valued, WalkOk, inst_word, no_reg, out_of };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };

use crate::walk::lanes::moved;
use crate::walk::memory::stores::MAX_ROWS;
use crate::walk::memory::{key_of, load_at};
use crate::walk::state::{Dest, Walk};
use ids::Class;
use machine::Width;
use mid::{Addr, BinOp, INSTS, Inst, Operand, REGS, Reg, Test, ThreeOp};
use mid_func::operand::{reg, same};

fn is_tested(test: Test, r: Reg) -> bool {
    match test {
        Test::Float { lhs, rhs, .. } => lhs.id == r.id || rhs.id == r.id,
        Test::Int { .. } => false,
    }
}

/// Whether the instruction wants the word in a vector register. One that takes many words is taken
/// to want it.
fn reads_in_place(inst: Inst, r: Reg) -> bool {
    match inst {
        Inst::Lanes { lhs, rhs, .. } => same(lhs, reg(r)) || same(rhs, reg(r)),
        Inst::FloatBin { lhs, rhs, .. } => lhs.id == r.id || rhs.id == r.id,
        Inst::Three {
            op: ThreeOp::Fma { .. },
            a,
            b,
            c,
            ..
        } => a.id == r.id || b.id == r.id || c.id == r.id,
        Inst::FloatNeg { src, .. }
        | Inst::FloatToFloat { src, .. }
        | Inst::FloatToInt { src, .. } => src.id == r.id,
        Inst::Set { test, .. } => is_tested(test, r),
        Inst::Select { test, yes, no, .. } => {
            is_tested(test, r) || same(yes, reg(r)) || same(no, reg(r))
        }
        Inst::Store { src, .. } => same(src, reg(r)),
        Inst::Block { .. } | Inst::Call { .. } => true,
        _ => false,
    }
}

/// The most parts of a word that are followed.
const PARTS: usize = 8;

/// The general registers that hold the word, or a part of it.
#[derive(Drop)]
struct Parts {
    regs: [Reg; PARTS],
    len: usize,
}

impl Parts {
    fn has(&self, a: Operand) -> bool {
        for k in 0..self.len {
            if same(a, reg(self.regs[k % PARTS])) {
                return true;
            }
        }
        false
    }

    fn add(&mut self, r: Reg) {
        if self.len < PARTS {
            self.regs[self.len] = r;
            self.len += 1;
        }
    }

    /// Notes the register that the instruction cuts out of a part.
    fn follow(&mut self, inst: Inst) {
        match inst {
            Inst::Zext { dst, src, .. } if self.has(reg(src)) => self.add(dst),
            Inst::Bin {
                op: BinOp::Shr | BinOp::And,
                dst,
                lhs,
                ..
            } if self.has(lhs) => self.add(dst),
            _ => {}
        }
    }
}

/// Whether a row of the block moves `dst` to a general register, no row wants it where it is, and
/// no part of it goes back, as a lane of floats does. The block's end and later blocks are not
/// searched.
fn leaves(w: &Walk, dst: Reg) -> bool
    requires { WalkOk w.now }
{
    let insts = w.f.blocks[w.block.id as usize].insts;
    let end = insts.first as usize + insts.len as usize;
    if insts.len > MAX_ROWS || end > INSTS {
        return false;
    }
    let mut parts = Parts {
        regs: [dst; PARTS],
        len: 0,
    };
    for row in insts.first as usize..end {
        let inst = w.f.insts[row];
        if let Inst::Move { dst: to, src } = inst {
            let is_general = w.f.classes[to.id as usize % REGS] == Class::Int;
            if !is_general && (same(src, reg(dst)) || parts.has(src)) {
                return false;
            }
            if same(src, reg(dst)) {
                parts.add(to);
            }
        }
        if reads_in_place(inst, dst) {
            return false;
        }
        parts.follow(inst);
    }
    parts.len != 0
}

/// Whether the load is to go to a general register. A word that a vector register holds stays
/// there.
pub fn is_wanted(w: &Walk, dst: Reg, width: Width, at: Addr) -> bool
    requires { WalkOk w.now }
{
    let key = key_of(w.version.nth, Class::Float, width, at);
    match w.t.table.find(&w.analyses.dom, &key, w.block) {
        Some(_) => false,
        None => leaves(w, dst),
    }
}

/// The move into `dst` is dead if the block's moves out of it were its only reads.
pub fn load(w: &mut Walk, dst: Reg, width: Width, at: Addr) -> Reg
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × AddrLive (out_of w.old) at }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (AddrPremise at)
          (inst_word (a_inst_load width no_reg at))
          (Operand.Reg result)
    }
{
    let word = load_at(w, Dest::Fresh, Class::Int, width, at);
    moved(w, Dest::Reg { reg: dst }, word)
}
