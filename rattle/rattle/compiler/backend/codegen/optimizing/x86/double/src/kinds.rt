// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a row is to the search for pairs.

use crate::find::takes_seeds;
use crate::handed::{holds_loads, is_handed_on, loads_frame};
use crate::reading::{depth_of, insts_of};
use crate::{Tables, at_row, put, read};
use ids::Signatures;
use wide_low::Loc;
use wide_x64_low::{Func, Inst};
use x64::{Op, Xm};

/// A row pairs with one of its own kind alone.
#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    /// It never pairs.
    Other,
    /// A load of bytes that may just have been handed over. It stays single, and may fill a half.
    Half,
    Vector,
    Load,
    Store,
    Shift,
    Shuffle,
    Fma,
    Move,
    Havoc,
}

pub fn kind_of(inst: Inst) -> Kind {
    match inst {
        Inst::Op { op } => match op {
            Op::Vector {
                src: Xm::Xmm { .. },
                ..
            } => Kind::Vector,
            Op::VecLoad { .. } => Kind::Load,
            Op::VecStore { .. } => Kind::Store,
            Op::ShiftLanes { .. } => Kind::Shift,
            Op::Pshufd { .. } => Kind::Shuffle,
            Op::MixLanes {
                src: Xm::Xmm { .. },
                ..
            } => Kind::Fma,
            _ => Kind::Other,
        },
        Inst::Move {
            dst: Loc::Xmm { .. },
            src: Loc::Xmm { .. },
        } => Kind::Move,
        Inst::Havoc {
            dst: Loc::Xmm { .. },
        } => Kind::Havoc,
        _ => Kind::Other,
    }
}

impl Tables {
    fn is_taken(&self, x: u32) -> bool {
        let row = read(&self.last, x as usize, 0) as usize;
        read(&self.defs, x as usize, 0) == 1 && read(&self.kinds, row, Kind::Other) == Kind::Half
    }

    /// Whether two loads that stay single fill the halves, as deep in loops as each other.
    pub fn are_taken(&self, low: u32, high: u32) -> bool {
        let depth = read(&self.depths, low as usize, 0);
        self.is_taken(low) && self.is_taken(high) && depth == read(&self.depths, high as usize, 0)
    }

    /// Lists what the searches read of each row. A load that a widening reads stays single, since
    /// the widening takes its 16 bytes whole. With `hands` the rules of `handed` hold.
    pub fn note_kinds(&mut self, f: &Func, sigs: &Signatures, b: usize, hands: bool) {
        let seeds = takes_seeds(f, b);
        put(&mut self.seeds, b, seeds);
        let first = insts_of(f, b).first as usize;
        let end = first + insts_of(f, b).len as usize;
        let all = hands && !seeds && holds_loads(f, b);
        for i in first..end {
            put(
                &mut self.handed,
                i,
                hands && !seeds && is_handed_on(f, b, i),
            );
            let kind = if self.feeds_zip(f, sigs, i, end) {
                Kind::Other
            } else if all && kind_of(at_row(f, i)) == Kind::Load
                || hands && !seeds && loads_frame(f, i)
            {
                Kind::Half
            } else {
                kind_of(at_row(f, i))
            };
            self.takes_all &= kind != Kind::Load || depth_of(f, b) > 0;
            put(&mut self.kinds, i, kind);
        }
    }
}
