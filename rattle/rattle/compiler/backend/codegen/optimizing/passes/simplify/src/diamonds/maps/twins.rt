// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The phis whose ways in all compute one thing, as a counter's step that threading copied into
//! each arm. Such a phi picks nothing.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::ssa::roles::Roles;
use mid::{Func, INSTS, Inst, Operand, REGS, Reg};
use mid_func::operand::same;

/// The row that computes a value, or each input of a phi.
#[derive(Clone, Copy)]
pub enum Made {
    Unseen,
    By { row: u32 },
    Mixed,
}

#[derive(Drop)]
pub struct Twins {
    pub of: [Made; REGS],
}

fn are_alike(a: Inst, b: Inst) -> bool {
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = a
    else {
        return false;
    };
    match b {
        Inst::Bin {
            op: other,
            s: size,
            lhs: x,
            rhs: y,
            ..
        } => op == other && s == size && same(lhs, x) && same(rhs, y),
        _ => false,
    }
}

fn line_at(f: &Func, row: u32) -> Inst {
    if (row as usize) < INSTS {
        f.insts[row as usize]
    } else {
        Inst::Nop
    }
}

/// What is known of a phi once `next` joins the inputs that `before` tells of.
fn joined(f: &Func, before: Made, next: Made) -> Made {
    match (before, next) {
        (Made::Unseen, Made::By { .. }) => next,
        (Made::By { row }, Made::By { row: other }) => {
            if are_alike(line_at(f, row), line_at(f, other)) {
                before
            } else {
                Made::Mixed
            }
        }
        _ => Made::Mixed,
    }
}

impl Twins {
    fn made(&self, r: Reg) -> Made {
        if (r.id as usize) < REGS {
            self.of[r.id as usize]
        } else {
            Made::Mixed
        }
    }

    fn note(&mut self, r: Reg, made: Made) {
        if (r.id as usize) < REGS {
            self.of[r.id as usize] = made;
        }
    }

    fn note_input(&mut self, f: &Func, phi: Reg, src: Operand) {
        let next = match src {
            Operand::Reg { reg } => self.made(reg),
            Operand::Imm { .. } => Made::Mixed,
        };
        let made = joined(f, self.made(phi), next);
        self.note(phi, made);
    }

    pub fn fill(&mut self, f: &Func, roles: &Roles)
        requires { Good f.now }
    {
        for r in 0..f.nregs {
            self.of[r] = Made::Unseen;
        }
        for b in 0..f.nblocks {
            let insts = f.blocks[b].insts;
            for row in insts.first..insts.first.saturating_add(insts.len) {
                if let Inst::Bin { dst, .. } | Inst::Lea { dst, .. } = line_at(f, row) {
                    self.note(dst, Made::By { row });
                }
            }
        }
        for b in 0..f.nblocks {
            let insts = f.blocks[b].insts;
            for row in insts.first..insts.first.saturating_add(insts.len) {
                if let Inst::Move { dst, src } = line_at(f, row) {
                    if (dst.id as usize) < REGS && roles.is_phi(dst) {
                        self.note_input(f, dst, src);
                    }
                }
            }
        }
    }

    pub fn picks(&self, phi: Reg) -> bool {
        !matches!(self.made(phi), Made::By { .. })
    }
}
