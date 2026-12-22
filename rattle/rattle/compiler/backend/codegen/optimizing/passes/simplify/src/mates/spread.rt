// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that two neighboring lines of a loop both read, and that are written outside it or loaded.

use crate::mates::{Source, Tables, line};
use ids::Run;
use mid::{Func, Inst, LaneOp, Operand, Reg};
use mid_func::operand::{imm, same};

/// The operands of a line on lanes.
fn sides(inst: Inst) -> (Operand, Operand) {
    match inst {
        Inst::Lanes { lhs, rhs, .. } => (lhs, rhs),
        _ => (imm(0), imm(0)),
    }
}

/// Whether the line reads the word where neither neighbor does.
fn reads_alone(f: &Func, insts: Run, k: u32, a: Operand) -> bool {
    let at = |k: u32| {
        line(
            f,
            insts
                .first
                .saturating_add(k.min(insts.len.saturating_sub(1))),
        )
    };
    if let Inst::Store { src, .. } | Inst::Move { src, .. } = at(k) {
        return same(src, a);
    }
    let (own, above, below) = (
        sides(at(k)),
        sides(at(k.saturating_sub(1))),
        sides(at(k.saturating_add(1))),
    );
    let left = same(own.0, a) && !same(above.0, a) && !same(below.0, a);
    left || (same(own.1, a) && !same(above.1, a) && !same(below.1, a))
}

/// Whether the line can fill both halves of a register by itself.
fn spreads_alone(inst: Inst) -> bool {
    match inst {
        Inst::Load { .. } => true,
        Inst::Lanes {
            op: LaneOp::Pick { .. },
            lhs,
            rhs,
            ..
        } => same(lhs, rhs),
        _ => false,
    }
}

impl Tables {
    /// Whether the word is loaded, and the block only spreads it, which a load can do.
    fn is_loaded_to_spread(&mut self, f: &Func, insts: Run, reg: Reg) -> bool {
        let word = self.word(reg);
        let Source::Row { row, .. } = word.source else {
            return false;
        };
        if word.is_plain || !spreads_alone(line(f, row)) || !self.has_scans() {
            return false;
        }
        self.scans = self.scans.saturating_add(1);
        !(0..insts.len).any(|k| reads_alone(f, insts, k, Operand::Reg { reg }))
    }

    fn keep_loaded(&mut self, f: &Func, insts: Run, a: Operand, b: Operand) {
        if let Operand::Reg { reg } = a {
            if same(a, b) && self.is_loaded_to_spread(f, insts, reg) {
                self.set_plain(reg);
            }
        }
    }

    fn keep_whole(&mut self, a: Operand, b: Operand, depth: u8) {
        if let Operand::Reg { reg } = a {
            if same(a, b) && self.word(reg).depth < depth {
                self.set_plain(reg);
            }
        }
    }

    /// Such a word goes to both halves of a register once, before the loop. As a half it would be
    /// spread again in each turn.
    pub fn note_spread(&mut self, f: &Func, insts: Run, depth: u8) {
        for k in 1..insts.len {
            let row = insts.first.saturating_add(k);
            if let Inst::Lanes { op, lhs, rhs, .. } = line(f, row - 1) {
                if let Inst::Lanes { lhs: a, rhs: b, .. } = line(f, row) {
                    self.keep_whole(lhs, a, depth);
                    self.keep_whole(rhs, b, depth);
                    if let LaneOp::Float { .. } = op {
                        self.keep_loaded(f, insts, lhs, a);
                        self.keep_loaded(f, insts, rhs, b);
                    }
                }
            }
        }
    }
}
