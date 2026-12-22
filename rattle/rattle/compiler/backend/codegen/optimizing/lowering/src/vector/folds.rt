// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Folds by operators for which the order of the lanes doesn't matter.

ghost { from Rattle.lanes_theory.specs.Lane use lane, per };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.o3_tracking.specs.Operations use bytes_in };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, Makes, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use ComputesWhen };
ghost { from Rattle.to_mid.specs.Internal.Words.Cooking use HasSide };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Folding use FoldsBy, HoldsTotal, regroups, total as total_
};
ghost { from Rattle.to_mid.specs.Internal.Words.Vectors use ShowAll, Shows, Yields, YieldsWord };
ghost { from Rattle.to_mid.specs.Internal.Words.Ways use on_lane };
ghost { from Rattle.to_mid.types use vector-Side as Side };
ghost { from RattleLemmas.Options use IfSome };

use super::shuffles::per;
use super::words::{both, direct, line, pair_at};
use super::{Lanes, Side};
use crate::builder::{Builder, Word, number};
use crate::operator::long::Long;
use crate::scalar::{Scalar, bytes_in};
use crate::value::Value;
use ids::Class;
use machine::Width;
use mid::{BinOp, Cond, LaneOp, VectorOp};
use mir::BinaryOp;

/// With no more lanes, one at a time is as short.
const FEW_LANES: u32 = 2;

fn regroups(by: LaneOp) -> bool
    ensures { result ≡ regroups by }
{
    match by {
        LaneOp::Each { op } => matches!(
            op,
            BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor
        ),
        LaneOp::Choose { cond } => matches!(cond, Cond::Ult | Cond::Ugt | Cond::Slt | Cond::Sgt),
        _ => false,
    }
}

pub(super) fn line_for(op: BinaryOp, kind: Scalar, start: Width, lanes: Lanes) -> Option<LaneOp>
    requires { lanes.count ≤ 64 }
    ensures { IfSome result (FoldsBy op kind start lanes) }
{
    let Scalar::Int(int) = kind else {
        return None;
    };
    if int.width != lanes.width || start != lanes.width {
        return None;
    }
    if lanes.size() % 16 != 0 || lanes.count <= FEW_LANES {
        return None;
    }
    let by = direct(op, int)?;
    if regroups(by) { Some(by) } else { None }
}

/// Two words with the total of all pairs of words.
fn across(out: &mut Builder, by: LaneOp, value: Value, lanes: Lanes) -> Long
    requires { HasSide out.old (Side.Lanes value lanes) }
    ensures value {
        (regroups by ≡ true) × (lanes.count * bytes_in lanes.width % 16 ≡ 0) × (0 < lanes.count)
        → Yields out.old out.new
            (λ world regs. Shows world regs (Side.Lanes value lanes))
            λ _ regs. HoldsTotal by lanes.width regs result lanes.count
    }
    ensures exists { MakesLong out.old out.new result }
{
    let (mut pair, count) = (pair_at(out, Side::Lanes(value, lanes), 0), lanes.size() / 8);
    let mut index: u32 = 2;
    while index < count {
        let next = pair_at(out, Side::Lanes(value, lanes), index);
        pair = both(out, by, lanes.width, pair, next);
        index += 2;
    }
    pair
}

/// A word with the total in its first lane.
fn within(out: &mut Builder, by: LaneOp, w: Width, word: Word) -> Word
    requires { Has out.old word }
    ensures value {
        regroups by ≡ true
        → ComputesWhen out.old out.new
            (λ _ _. Unit)
            λ _ regs.
              lane w (operand regs result) 0 ≡ total_ by w (per w) (lane w (operand regs word))
    }
    ensures exists { Makes out.old out.new result }
{
    let (mut rest, mut left) = (word, per(w));
    while left > 1 {
        left /= 2;
        let places = number((left * bytes_in(w) * 8) as u64);
        let down = LaneOp::Vector { op: VectorOp::Shr };
        let upper = line(out, Class::Float, down, Width::W64, rest, places);
        rest = line(out, Class::Float, by, w, rest, upper);
    }
    rest
}

pub(super) fn folded(out: &mut Builder, by: LaneOp, start: Word, value: Value, lanes: Lanes) -> Word
    requires { HasSide out.old (Side.Lanes value lanes) × Has out.old start }
    ensures value {
        let first = Side.Scalar start lanes.width in
        (regroups by ≡ true) × (lanes.count * bytes_in lanes.width % 16 ≡ 0) × (0 < lanes.count)
        → YieldsWord out.old out.new result
            (λ world regs. ShowAll world regs first (Side.Lanes value lanes) first)
            λ _ it. on_lane by lanes.width (it.first 0) (total_ by lanes.width lanes.count it.second)
    }
    ensures exists { Makes out.old out.new result }
{
    let (pair, w) = (across(out, by, value, lanes), lanes.width);
    let joined = line(out, Class::Float, by, w, pair.low, pair.high);
    let rest = within(out, by, w, joined);
    let all = line(out, Class::Float, by, w, start, rest);
    out.truncate(w, all)
}
