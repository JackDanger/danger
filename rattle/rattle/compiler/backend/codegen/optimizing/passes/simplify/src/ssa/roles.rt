// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which registers of a function in SSA form are phi registers. See `ssa`.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.simplify.specs.View use phi_of };
ghost { from std.Option use none, some };

use ids::Label;
use mid::{BLOCKS, Func, INSTS, Inst, Operand, REGS, Reg};

pub const PHIS: usize = wide_limits::PHIS;

#[derive(Clone, Copy)]
pub enum Role {
    /// Written once.
    Value,
    /// Written by each predecessor of `block`, and read only by the move to `result` at the start
    /// of `block`. `nth` numbers the phi and is below `PHIS`.
    Phi { block: Label, result: Reg, nth: u32 },
}

#[derive(Drop)]
pub struct Roles {
    pub of: [Role; REGS],
}

impl Roles {
    /// Takes the first `n` rows of another table, one by one, since the whole would pass over the
    /// stack.
    pub fn copy(&mut self, from: &Roles, n: usize)
        requires { (length self.old.of ≡ REGS) × (length from.now.of ≡ REGS) }
        ensures { length self.new.of ≡ REGS }
    {
        for r in 0..n.min(REGS) {
            self.of[r] = from.of[r];
        }
    }

    /// Names anew the block of each phi, after blocks got new labels.
    pub fn follow_blocks(&mut self, f: &Func)
        requires { length self.old.of ≡ REGS }
        ensures { length self.new.of ≡ REGS }
    {
        for b in 0..f.nblocks.min(BLOCKS) {
            let (block, insts) = (Label { id: b as u32 }, f.blocks[b].insts);
            for row in insts.first..insts.first.saturating_add(insts.len) {
                self.follow_line(block, f.insts[row as usize % INSTS]);
            }
        }
    }

    fn follow_line(&mut self, block: Label, inst: Inst)
        requires { length self.old.of ≡ REGS }
        ensures { length self.new.of ≡ REGS }
    {
        if let Inst::Move {
            dst,
            src: Operand::Reg { reg },
        } = inst
        {
            let at = reg.id as usize % REGS;
            if let Role::Phi { result, nth, .. } = self.of[at] {
                if result.id == dst.id {
                    self.of[at] = Role::Phi { block, result, nth };
                }
            }
        }
    }

    pub fn is_phi(&self, reg: Reg) -> bool
        requires { reg.id < REGS }
        ensures {
            (result ≡ true → ((a : ℕ × ℕ) × (phi_of self.now reg.id ≡ some a)))
            × (result ≡ false → phi_of self.now reg.id ≡ none)
        }
    {
        match self.of[reg.id as usize] {
            Role::Value => false,
            Role::Phi { .. } => true,
        }
    }
}
