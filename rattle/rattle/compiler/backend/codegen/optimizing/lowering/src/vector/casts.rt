// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts between integers that give all lanes twice or four times the width, or half of it.

ghost { use Rattle.lanes_theory.specs.Lane };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use LaneOp };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, HasLong, Makes, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use GivesIn, floats_of };
ghost { from Rattle.to_mid.specs.Internal.Words.Cooking use HasSide };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Resizing use
    between, doubles, halved, halving, low_halves, widened, widening, widens
};
ghost { from Rattle.to_mid.specs.Internal.Words.Vectors use Shows, Yields };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Ways use FillsWords, IsPair, IsValueWay, Joins, Parts
};
ghost {
  from Rattle.to_mid.types use
    scalar-Scalar as Scalar, vector-Side as Side, vector-lanes-Recipe as Recipe
};
ghost { from RattleLemmas.Options use IfSome };

use super::words::{Way, both, line, pair_at, twice, word_at};
use super::{Lanes, Side};
use crate::builder::{Builder, Word, number};
use crate::operator::long::Long;
use crate::scalar::{Int, bytes_in};
use crate::value::Value;
use ids::Class;
use machine::Width;
use mid::{BinOp, LaneOp, VectorOp};
use mir::Mode;

/// What becomes of a number that is too wide.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Halving {
    Cut,
    NearestSigned,
    NearestUnsigned,
}

fn doubles(narrow: Width, wide: Width) -> bool
    ensures { result ≡ doubles narrow wide }
{
    matches!(
        (narrow, wide),
        (Width::W8, Width::W16) | (Width::W16, Width::W32) | (Width::W32, Width::W64)
    )
}

fn widens(narrow: Width, wide: Width) -> bool
    ensures { result ≡ widens narrow wide }
{
    let is_fourfold = matches!(
        (narrow, wide),
        (Width::W8, Width::W32) | (Width::W16, Width::W64)
    );
    is_fourfold || doubles(narrow, wide)
}

/// The width between two of which one is four times the other.
fn between(narrow: Width, wide: Width) -> Option<Width>
    ensures { result ≡ between narrow wide }
{
    match (narrow, wide) {
        (Width::W8, Width::W32) => Some(Width::W16),
        (Width::W16, Width::W64) => Some(Width::W32),
        _ => None,
    }
}

/// Whether the sign fills the new bits.
fn widening(mode: Mode, from: Int, to: Int) -> Option<bool>
    ensures { result ≡ widening mode from to }
{
    match mode {
        Mode::Strict => Some(from.signed && to.signed),
        Mode::Wrapping => Some(from.signed),
        Mode::Saturating if from.signed && !to.signed => None,
        Mode::Saturating => Some(from.signed),
        Mode::AnyNan => None,
    }
}

fn halving(mode: Mode, from: Int, to: Int) -> Option<Halving>
    ensures { result ≡ halving mode from to }
{
    match mode {
        Mode::Strict | Mode::Wrapping => Some(Halving::Cut),
        Mode::Saturating if from.signed && to.is_narrow() => {
            Some(if to.signed {
                Halving::NearestSigned
            } else {
                Halving::NearestUnsigned
            })
        }
        Mode::Saturating | Mode::AnyNan => None,
    }
}

pub(super) fn way(mode: Mode, from: Int, to: Int, source: Side, made: Lanes) -> Option<Way>
    requires { made.count ≤ 64 }
    ensures {
        IfSome result λ way.
          IsValueWay made (Recipe.Cast mode (Scalar.Int from) (Scalar.Int to) source) way
          × FillsWords made
    }
{
    let Side::Lanes(value, lanes) = source else {
        return None;
    };
    if lanes.width != from.width || made.width != to.width {
        return None;
    }
    let has_words = made.count * bytes_in(from.width) % 8 == 0;
    if widens(from.width, to.width) && has_words && made.fills_words() {
        return Some(Way::Widen(widening(mode, from, to)?, value, lanes));
    }
    if doubles(to.width, from.width) && made.fills_words() {
        return Some(Way::Halve(halving(mode, from, to)?, value, lanes));
    }
    None
}

/// The two words with lanes of twice the width that the halves of `own` give.
fn parted(out: &mut Builder, signs: bool, w: Width, own: Word) -> Long
    requires { Has out.old own }
    ensures value { Parts out.old out.new signs w own result }
    ensures exists { MakesLong out.old out.new result }
{
    if signs {
        let (first, second) = (VectorOp::ExtendLow, VectorOp::ExtendHigh);
        let low = line(out, Class::Float, LaneOp::Vector { op: first }, w, own, own);
        let high = line(
            out,
            Class::Float,
            LaneOp::Vector { op: second },
            w,
            own,
            own,
        );
        return Long { low, high };
    }
    let (first, second, zero) = (VectorOp::ZipLow, VectorOp::ZipHigh, number(0));
    let low = line(
        out,
        Class::Float,
        LaneOp::Vector { op: first },
        w,
        own,
        zero,
    );
    let high = line(
        out,
        Class::Float,
        LaneOp::Vector { op: second },
        w,
        own,
        zero,
    );
    Long { low, high }
}

/// Four words of the result come from the pair, two from each word.
fn half_for(pair: Long, index: u32) -> Word
    ensures { (index % 4 < 2 → result ≡ pair.low) × (2 ≤ index % 4 → result ≡ pair.high) }
{
    if index % 4 < 2 { pair.low } else { pair.high }
}

/// The words `index` and `index + 1`, from the halves of one word, or from the quarters of a half.
pub(super) fn widened(
    out: &mut Builder,
    signs: bool,
    value: Value,
    lanes: Lanes,
    wide: Width,
    index: u32,
) -> Long
    requires { HasSide out.old (Side.Lanes value lanes) × (index < 64) }
    ensures value {
        (widens lanes.width wide ≡ true) × FillsWords lanes × (index % 2 ≡ 0)
        → Yields out.old out.new
            (λ world regs. Shows world regs (Side.Lanes value lanes))
            λ _ regs bits.
              IsPair regs wide lanes.count index
                (λ lane. widened signs lanes.width wide (bits lane))
                result
    }
    ensures exists { MakesLong out.old out.new result }
{
    let Some(middle) = between(lanes.width, wide) else {
        let own = word_at(out, value, lanes, index / 2);
        return parted(out, signs, lanes.width, own);
    };
    let own = word_at(out, value, lanes, index / 4);
    let halves = parted(out, signs, lanes.width, own);
    let half = half_for(halves, index);
    parted(out, signs, middle, half)
}

fn low_halves(w: Width) -> u64
    ensures { result ≡ low_halves w }
{
    match w {
        Width::W8 => 0x00FF_00FF_00FF_00FF,
        _ => 0x0000_FFFF_0000_FFFF,
    }
}

fn packed(out: &mut Builder, op: VectorOp, w: Width, pair: Long) -> Word
    requires { HasLong out.old pair }
    ensures value {
        GivesIn out.old out.new result
          (λ _ _. true)
          λ world regs.
            Lane.result
              (floats_of world)
              (LaneOp.Vector op)
              w
              (operand regs pair.low)
              (operand regs pair.high)
    }
    ensures exists { Makes out.old out.new result }
{
    line(
        out,
        Class::Float,
        LaneOp::Vector { op },
        w,
        pair.low,
        pair.high,
    )
}

/// One word with lanes of width `w`, from two.
fn joined(out: &mut Builder, how: Halving, w: Width, wide: Width, pair: Long) -> Word
    requires { HasLong out.old pair }
    ensures value { doubles w wide ≡ true → Joins out.old out.new how w wide pair result }
    ensures exists { Makes out.old out.new result }
{
    match how {
        Halving::Cut if w == Width::W32 => packed(out, VectorOp::Narrow, w, pair),
        Halving::Cut => {
            let mask = twice(number(low_halves(w)));
            let kept = both(out, LaneOp::Each { op: BinOp::And }, wide, pair, mask);
            packed(out, VectorOp::Pack, w, kept)
        }
        Halving::NearestSigned => packed(out, VectorOp::PackSigned, w, pair),
        Halving::NearestUnsigned => packed(out, VectorOp::Pack, w, pair),
    }
}

/// The words `index` and `index + 1`, each from two.
pub(super) fn halved(
    out: &mut Builder,
    how: Halving,
    value: Value,
    lanes: Lanes,
    w: Width,
    index: u32,
) -> Long
    requires { HasSide out.old (Side.Lanes value lanes) × (index < 64) }
    ensures value {
        (doubles w lanes.width ≡ true) × FillsWords lanes
        → Yields out.old out.new
            (λ world regs. Shows world regs (Side.Lanes value lanes))
            λ _ regs bits. IsPair regs w lanes.count index (λ lane. halved how w (bits lane)) result
    }
    ensures exists { MakesLong out.old out.new result }
{
    let first = pair_at(out, Side::Lanes(value, lanes), 2 * index);
    let second = pair_at(out, Side::Lanes(value, lanes), 2 * index + 2);
    let low = joined(out, how, w, lanes.width, first);
    let high = joined(out, how, w, lanes.width, second);
    Long { low, high }
}
