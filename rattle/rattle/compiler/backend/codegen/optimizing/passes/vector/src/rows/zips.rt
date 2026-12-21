// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rows that join a half of one word with a half of another.

ghost { from Rattle.lanes_theory.specs.Lane use result as lane_result };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use LaneOp };
ghost {
  from Rattle.vector.specs.Groups use Held as Owned, Ready as IsReady, Shaped, Wrote, group_of
};
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, Stays, turns, value_of };
ghost { from Rattle.vector.specs.Zips use Summed, ZipsBy, zip_op };
ghost { from Rattle.vector_theory.specs.Carries use Carries };

use crate::body::{Body, floats};
use crate::groups::{Emitter, Group, each};
use crate::turn::takes_line;
use machine::Width;
use mid::{BinOp, LaneOp, Operand, VectorOp};
use mid_func::operand::imm;

/// Whether the line joins halves, and if so the high ones.
pub fn halves(op: LaneOp, w: Width) -> Option<bool>
    ensures { ZipsBy op w result }
{
    let Width::W32 = w else {
        return None;
    };
    let LaneOp::Vector { op } = op else {
        return None;
    };
    match op {
        VectorOp::ZipLow => Some(false),
        VectorOp::ZipHigh => Some(true),
        _ => None,
    }
}

/// Whether a line on the two halves of a word is as good on a row of words.
pub fn keeps_word(op: LaneOp, w: Width) -> bool {
    takes_line(op, w) || (w == Width::W32 && matches!(op, LaneOp::Pick { .. }))
}

/// `low`, with `high` moved up by half a word.
fn above(e: &mut Emitter, low: Group, high: Group) -> Group
    requires { IsReady e.old × Shaped e.old low Width.W64 × Shaped e.old high Width.W64 }
    ensures {
        Shaped e.new result Width.W64 × Wrote e.old e.new (Summed e.old.turns result low high)
    }
{
    let raised = e.shift(VectorOp::Shl, high, 32);
    e.wordwise(each(BinOp::Add), low, raised)
}

fn lows(e: &mut Emitter, a: Group, b: Group) -> Group
    requires { IsReady e.old × Shaped e.old a Width.W64 × Shaped e.old b Width.W64 }
    ensures {
        Shaped e.new result Width.W64
        × Wrote e.old e.new (λ φ ρ ρ'. (f g : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ (group_of b) g
            → Carries e.old.turns ρ'
                (group_of result)
                (λ j. lane_result φ (LaneOp.Vector (zip_op false)) Width.W32 (f j) (g j)))
    }
{
    let mask = e.splat(imm(0xffff_ffff), Width::W64);
    let low = e.wordwise(each(BinOp::And), a, mask);
    above(e, low, b)
}

fn highs(e: &mut Emitter, a: Group, b: Group) -> Group
    requires { IsReady e.old × Shaped e.old a Width.W64 × Shaped e.old b Width.W64 }
    ensures {
        Shaped e.new result Width.W64
        × Wrote e.old e.new (λ φ ρ ρ'. (f g : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ (group_of b) g
            → Carries e.old.turns ρ'
                (group_of result)
                (λ j. lane_result φ (LaneOp.Vector (zip_op true)) Width.W32 (f j) (g j)))
    }
{
    let low = e.shift(VectorOp::Shr, a, 32);
    let high = e.shift(VectorOp::Shr, b, 32);
    above(e, low, high)
}

fn zipped(b: &mut Body, high: bool, lhs: Operand, rhs: Operand) -> Group
    requires { Set b.old }
    ensures {
        Shaped b.new.e result Width.W64
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ lhs
          → Stays σ μ ρ rhs
          → Carries (turns σ) ρ' (group_of result) (λ j.
            lane_result μ.m₀.space.floats
              (LaneOp.Vector (zip_op high))
              Width.W32
              (value_of σ μ lhs j)
              (value_of σ μ rhs j)))
    }
{
    let x = b.value(lhs, Width::W64);
    let y = b.value(rhs, Width::W64);
    if high {
        highs(&mut b.e, x, y)
    } else {
        lows(&mut b.e, x, y)
    }
}

/// The line for each word.
fn on_words(e: &mut Emitter, op: LaneOp, w: Width, a: Group, b: Group) -> Group
    requires { IsReady e.old × Shaped e.old a Width.W64 × Shaped e.old b Width.W64 }
    ensures {
        Shaped e.new result Width.W64
        × Wrote e.old e.new (λ φ ρ ρ'. (f g : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ (group_of b) g
            → Carries e.old.turns ρ' (group_of result) (λ j. lane_result φ op w (f j) (g j)))
    }
{
    let n = e.words(Width::W64);
    let made = e.fresh(Width::W64, 1);
    for q in 0..n {
        e.line(op, w, made.word(q), a.word(q), b.word(q));
    }
    made
}

fn whole(b: &mut Body, op: LaneOp, w: Width, lhs: Operand, rhs: Operand) -> Group
    requires { Set b.old }
    ensures {
        Shaped b.new.e result Width.W64
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ lhs
          → Stays σ μ ρ rhs
          → Carries
              (turns σ)
              ρ'
              (group_of result)
              (λ j. lane_result μ.m₀.space.floats op w (value_of σ μ lhs j) (value_of σ μ rhs j)))
    }
{
    let x = b.value(lhs, Width::W64);
    let y = b.value(rhs, Width::W64);
    on_words(&mut b.e, op, w, x, y)
}

/// The row of a line on lanes, whose result is wanted `at` that width.
pub fn line(b: &mut Body, op: LaneOp, w: Width, lhs: Operand, rhs: Operand, at: Width) -> Group
    requires { Set b.old }
    ensures {
        Owned b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ lhs
          → Stays σ μ ρ rhs
          → Carries
              (turns σ)
              ρ'
              (group_of result)
              (λ j. lane_result μ.m₀.space.floats op w (value_of σ μ lhs j) (value_of σ μ rhs j)))
    }
{
    if at == Width::W64 && keeps_word(op, w) {
        return whole(b, op, w, lhs, rhs);
    }
    if takes_line(op, w) {
        return floats::single(b, op, lhs, rhs);
    }
    let Some(high) = halves(op, w) else {
        b.e.need(false);
        return b.e.fresh(w, 1);
    };
    zipped(b, high, lhs, rhs)
}
