// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that moves hand on as mates.

use crate::mates::{Seat, Source, Tables};
use mid::{Func, Inst, Operand, Reg};

/// What two words hold, where moves of numbers write both.
#[derive(Clone, Copy)]
pub struct Numbers {
    pub are_known: bool,
    pub low: u64,
    pub high: u64,
}

pub const UNKNOWN: Numbers = Numbers {
    are_known: false,
    low: 0,
    high: 0,
};

pub fn numbers(first: Inst, second: Inst) -> Numbers {
    if let Inst::Move {
        src: Operand::Imm { bits: low },
        ..
    } = first
    {
        if let Inst::Move {
            src: Operand::Imm { bits: high },
            ..
        } = second
        {
            let are_known = true;
            return Numbers {
                are_known,
                low,
                high,
            };
        }
    }
    UNKNOWN
}

impl Tables {
    /// Whether a word that a move writes may sit in a half: it works on lanes, or is only stored.
    fn may_follow(&self, f: &Func, r: Reg) -> bool {
        let word = self.word(r);
        let Seat::Own = word.seat else {
            return false;
        };
        let is_stored = !word.is_plain
            && word.mixes == 0
            && word.copied_at.is_none()
            && self.has_room();
        self.may_move(f, r) || is_stored
    }

    /// Two moves of the halves of one register. Moves to phi registers are left to `phis`, which
    /// seats their results with them.
    pub(super) fn pair_moves(&mut self, f: &Func, first: Inst, second: Inst) -> bool {
        let Inst::Move {
            dst,
            src: Operand::Reg { reg: x },
        } = first
        else {
            return false;
        };
        let Inst::Move {
            dst: high,
            src: Operand::Reg { reg: y },
        } = second
        else {
            return false;
        };
        let Source::Row { .. } = self.word(dst).source else {
            return false;
        };
        let Source::Row { .. } = self.word(high).source else {
            return false;
        };
        if self.are_mates(x, y) && self.may_follow(f, dst) && self.may_follow(f, high) {
            self.join(dst, high);
            return true;
        }
        false
    }
}
