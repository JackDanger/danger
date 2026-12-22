// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The set bits of each lane: a table gives those of four bits, and the counts add up.

ghost { from Rattle.lanes_theory.specs.Lane use result as done };
ghost { from Rattle.lanes_theory.specs.Lemmas.Lookups.Counting use Counts, CountsSmall, nibbles };
ghost { from Rattle.machine.specs.Sizes use size, width };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Ops use un };
ghost { from Rattle.mid.types use BinOp as Op, LaneOp, Operand, UnOp };
ghost { from Rattle.support.specs.Support use width_of };
ghost { from Rattle.vector.specs.Lanes.Counted use Lines, Words, half_of };
ghost {
  from Rattle.vector.specs.Groups use
    Held, Older, Ready as IsReady, Shaped, Wrote, group_of, splat_of, word_in, words_of
};
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, Stays, turns, value_of };
ghost { from Rattle.vector.specs.Lanes.Thirds use high_at };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Widths use bits };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::body::Body;
use crate::groups::{Emitter, Group, each, is_wider, vector};
use crate::rows::thirds::in_high;
use crate::widths;
use machine::{Size, Width};
use mid::{BinOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::operand::{imm, reg};
use support::word;

/// The counts of the bits of 0 to 7, and of 8 to 15.
const LOW: u64 = 0x0302_0201_0201_0100;

const HIGH: u64 = 0x0403_0302_0302_0201;

/// The sums of the bytes of both groups.
fn added(e: &mut Emitter, a: Group, b: Group) -> Group
    requires { IsReady e.old × Held e.old a × Shaped e.old b a.w }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (
            Lines
              (words_of e.old.turns a.w)
              (λ q. LaneOp.Each Op.Add)
              Width.W8 result
              (word_in a)
              (word_in b))
    }
{
    let (n, op) = (e.words(a.w), each(BinOp::Add));
    let made = e.fresh(a.w, 1);
    for q in 0..n {
        e.line(op, Width::W8, made.word(q), a.word(q), b.word(q));
    }
    made
}

/// The operation at the width `at` on each word and one more.
fn by_word(e: &mut Emitter, op: LaneOp, at: Width, a: Group, by: Operand) -> Group
    requires { IsReady e.old × Held e.old a × Older e.old by }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new
            (Lines (words_of e.old.turns a.w) (λ q. op) at result (word_in a) (λ q. by))
    }
{
    let n = e.words(a.w);
    let made = e.fresh(a.w, 1);
    for q in 0..n {
        e.line(op, at, made.word(q), a.word(q), by);
    }
    made
}

/// The same with a number in each lane of that width.
fn by_number(e: &mut Emitter, op: LaneOp, at: Width, a: Group, bits: u64) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ.
          Words (words_of e.old.turns a.w) (λ x y. x ≡ done φ op at y (splat_of at bits)) result a)
    }
{
    let by = e.splat(imm(bits), at).word(0);
    by_word(e, op, at, a, by)
}

fn half_for(is_high: bool, low: Operand, high: Operand) -> Operand
    ensures { result ≡ half_of is_high low high }
{
    if is_high { high } else { low }
}

/// One look-up for each word, in the half of the table that selection wants, to join those of a pair.
fn in_half(e: &mut Emitter, at: Group, low: Operand, high: Operand, other: bool) -> Group
    requires { IsReady e.old × Held e.old at × Older e.old low × Older e.old high }
    ensures {
        Shaped e.new result at.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (
            Lines
              (words_of e.old.turns at.w)
              (λ q. LaneOp.Lookup (high_at other q))
              Width.W8 result
              (λ q. half_of (high_at other q) low high)
              (word_in at))
    }
{
    let n = e.words(at.w);
    let made = e.fresh(at.w, 1);
    for q in 0..n {
        let is_high = in_high(q, other);
        let op = LaneOp::Lookup { high: is_high };
        let table = half_for(is_high, low, high);
        e.line(op, Width::W8, made.word(q), table, at.word(q));
    }
    made
}

fn looked_up(e: &mut Emitter, at: Group) -> Group
    requires { IsReady e.old × Held e.old at }
    ensures {
        Shaped e.new result at.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ. Words (words_of e.old.turns at.w) CountsSmall result at)
    }
{
    let low = e.splat(imm(LOW), Width::W64).word(0);
    let high = e.splat(imm(HIGH), Width::W64).word(0);
    let first = in_half(e, at, low, high, true);
    let second = in_half(e, at, low, high, false);
    e.wordwise(each(BinOp::Or), first, second)
}

/// The counts of the low four bits of each byte.
fn in_nibbles(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new
            (λ φ. Words (words_of e.old.turns a.w) (λ x y. CountsSmall x (nibbles φ y)) result a)
    }
{
    let kept = by_number(e, each(BinOp::And), Width::W8, a, 15);
    looked_up(e, kept)
}

fn in_bytes(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ. Words (words_of e.old.turns a.w) (Counts Width.W8) result a)
    }
{
    let low = in_nibbles(e, a);
    let moved = by_word(e, vector(VectorOp::Shr), Width::W16, a, imm(4));
    let high = in_nibbles(e, moved);
    added(e, low, high)
}

fn in_pairs(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ. Words (words_of e.old.turns a.w) (Counts Width.W16) result a)
    }
{
    let bytes = in_bytes(e, a);
    by_number(e, vector(VectorOp::MulAddBytes), Width::W8, bytes, 1)
}

fn in_quarters(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ. Words (words_of e.old.turns a.w) (Counts Width.W32) result a)
    }
{
    let pairs = in_pairs(e, a);
    by_number(e, vector(VectorOp::MulAdd), Width::W16, pairs, 1)
}

fn in_words(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ. Words (words_of e.old.turns a.w) (Counts Width.W64) result a)
    }
{
    let bytes = in_bytes(e, a);
    by_number(e, vector(VectorOp::SumAbs), Width::W8, bytes, 0)
}

fn in_lanes(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ. Words (words_of e.old.turns a.w) (Counts a.w) result a)
    }
{
    match a.w {
        Width::W8 => in_bytes(e, a),
        Width::W16 => in_pairs(e, a),
        Width::W32 => in_quarters(e, a),
        Width::W64 => in_words(e, a),
    }
}

/// The lanes that hold a number of this size that is at most `most`.
pub fn width_for(s: Size, most: u64) -> Width
    ensures {
        (result ≡ width_of s)
        ⊎ ((bits (width result) ≤ bits (width (width_of s))) × (most < 2 ^ bits (width result)))
    }
{
    widths::narrower(word::width_of(s), widths::fit(most))
}

pub fn count(b: &mut Body, s: Size, src: Reg) -> Group
    requires { Set b.old }
    ensures {
        Held b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ (Operand.Reg src)
          → Carries
              (turns σ)
              ρ'
              (group_of result)
              (λ j. un UnOp.CountOnes (size s) (cut (size s) (value_of σ μ (Operand.Reg src) j))))
    }
{
    let w = width_for(s, b.most(reg(src)));
    // Counts of words that end as narrow lanes cost more to pack than the processor's own count.
    let packs = w == Width::W64 && is_wider(w, b.p.widths.narrowest);
    b.e.need(!packs);
    let a = b.value(reg(src), w);
    in_lanes(&mut b.e, a)
}
