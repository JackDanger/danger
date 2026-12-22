// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that go through phi registers as mates.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::mates::copied::Place;
use crate::mates::{Seat, Source, Tables, is_phi, line};
use crate::ssa::roles::{Role, Roles};
use ids::Run;
use mid::{BLOCKS, Func, Inst, Operand, REGS, Reg};
use mid_flow::loops::Loops;

/// A move of `word` to `phi`, which its block moves on to `result`.
#[derive(Clone, Copy)]
struct Crossing {
    word: Reg,
    phi: Reg,
    result: Reg,
}

/// The move in the row, if its phi belongs to a block at another loop depth than `depth`.
fn crossing_at(f: &Func, loops: &Loops, roles: &Roles, depth: u8, row: u32) -> Option<Crossing> {
    let Inst::Move {
        dst: phi,
        src: Operand::Reg { reg: word },
    } = line(f, row)
    else {
        return None;
    };
    let Role::Phi { block, result, .. } = roles.of[phi.id as usize % REGS] else {
        return None;
    };
    if loops.depth[block.id as usize % BLOCKS] != depth {
        Some(Crossing { word, phi, result })
    } else {
        None
    }
}

impl Tables {
    fn join_phis(&mut self, f: &Func, x: Reg, y: Reg, p: Reg, q: Reg) {
        if self.may_move(f, p) && self.may_move(f, q) {
            self.join(x, y);
            self.join(p, q);
            self.has_new_phis = true;
        }
    }

    /// Two words that come from phi registers of one block move with them.
    pub(super) fn seat_phis(&mut self, f: &Func, x: Reg, y: Reg) {
        if let Source::Phi { phi, block } = self.word(x).source {
            if let Source::Phi {
                phi: other,
                block: same,
            } = self.word(y).source
            {
                if same.id == block.id {
                    self.join_phis(f, x, y, phi, other);
                }
            }
        }
    }

    /// A word copied from a phi register sits alone in a high half, and so does the phi.
    pub(super) fn want_high(&mut self, f: &Func, a: Operand) {
        let Operand::Reg { reg: x } = a else {
            return;
        };
        if let Source::Phi { phi, .. } = self.word(x).source {
            if self.may_move(f, x) && self.may_move(f, phi) {
                self.seat_alone(x);
                self.seat_alone(phi);
            }
        }
    }

    fn follow(&mut self, f: &Func, low: Crossing, high: Crossing) {
        if self.may_move(f, low.result) && self.may_move(f, high.result) {
            self.join_phis(f, low.result, high.result, low.phi, high.phi);
        }
    }

    fn seat_beside(&mut self, f: &Func, loops: &Loops, roles: &Roles, at: Place, low: Crossing)
        requires { Good f.now × Within_ at.rows f.now.ninsts }
    {
        for row in at.rows.first..at.rows.first + at.rows.len {
            if let Some(high) = crossing_at(f, loops, roles, at.depth, row) {
                if self.are_mates(low.word, high.word) {
                    return self.follow(f, low, high);
                }
            }
        }
    }

    /// Two mates that the block hands on, out of its loop or into another, stay mates there. Else
    /// each turn would copy the high word out, since the moves to the phis stand in the block.
    pub fn seat_crossings(&mut self, f: &Func, loops: &Loops, roles: &Roles, at: Place)
        requires { Good f.now × Within_ at.rows f.now.ninsts }
    {
        for row in at.rows.first..at.rows.first + at.rows.len {
            if let Some(low) = crossing_at(f, loops, roles, at.depth, row) {
                if let Seat::Low { .. } = self.seat(low.word) {
                    self.seat_beside(f, loops, roles, at, low);
                }
            }
        }
    }

    /// What the rows move to the register in the high half of `low`.
    fn high_input(&self, f: &Func, rows: Run, low: Reg) -> Option<Operand>
        requires { Sized f.now × Within_ rows f.now.ninsts }
    {
        for row in rows.first..rows.first + rows.len {
            if let Inst::Move { dst, src } = line(f, row) {
                if let Seat::High { low: of } = self.seat(dst) {
                    if of.id == low.id {
                        return Some(src);
                    }
                }
            }
        }
        None
    }

    fn want_input(&mut self, f: &Func, rows: Run, phi: Reg, input: Operand)
        requires { Sized f.now × Within_ rows f.now.ninsts }
    {
        if let Seat::Low { low } = self.seat(phi) {
            if let Some(high) = self.high_input(f, rows, low) {
                self.want(f, input, high);
            }
        }
    }

    fn want_inputs_in(&mut self, f: &Func, roles: &Roles, rows: Run)
        requires { Sized f.now × Within_ rows f.now.ninsts }
    {
        for row in rows.first..rows.first + rows.len {
            if let Inst::Move { dst, src } = line(f, row) {
                if is_phi(roles, dst) {
                    self.want_input(f, rows, dst, src);
                }
            }
        }
    }

    /// The inputs of two phi registers that are mates are read together on each edge. The last
    /// block comes first, since most inputs are written before the block that takes them.
    pub(super) fn want_inputs(&mut self, f: &Func, roles: &Roles)
        requires { Good f.now }
    {
        let mut b = f.nblocks;
        while b > 0 {
            b -= 1;
            self.want_inputs_in(f, roles, f.blocks[b].insts);
        }
    }
}
