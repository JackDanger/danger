// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word of lanes at a time. The lines for neighboring words stand side by side, so that selection
//! can join them.

ghost { use Rattle.lanes_theory.specs.Lane };
ghost { from Rattle.machine.specs.Sizes use width as Number_width_ };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use BinOp, LaneOp, VectorOp };
ghost { from Rattle.o3_lanes.specs.Lanes use top_bits };
ghost { from Rattle.o3_tracking.specs.Operations use bytes_in };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, Has, HasEachPart, HasLong, IsSound, Makes, MakesLong
};
ghost { from Rattle.to_mid.specs.Internal.Temporaries use GivesIn, floats_of };
ghost { from Rattle.to_mid.specs.Internal.Words.Cooking use HasSide };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Vectors use
    MakesWords, Shows, Yields, YieldsWord, width_in
};
ghost {
  from Rattle.to_mid.specs.Internal.Words.Ways use
    Blends, Both, FillsWords, HasWay, IsPair, IsTestWay, IsValueWay, IsWord, Repeats, ShiftsByLane,
    ShowsWay, Suits, direct, each_shift, made_by, shift, suits
};
ghost {
  from Rattle.to_mid.types use
    scalar-Scalar as Scalar, vector-Side as Side, vector-lanes-Recipe as Recipe,
    vector-words-Way as Way
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleLemmas.Widths use sign_place as hbits };

use super::casts::{self, Halving};
use super::lanes::Recipe;
use super::{Lanes, Side, bits, floats, lookups, part};
use crate::builder::{Builder, Word, number, word};
use crate::operator::integer::condition;
use crate::operator::long::Long;
use crate::scalar::{Int, Scalar, bytes_in};
use crate::value::{self, Part, Source, Value};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, Inst, LaneOp, VectorOp};
use mir::{BinaryOp, Mode, UnaryOp};

/// How each word of a result comes from the operands' words in its place.
#[derive(Clone, Copy)]
pub(crate) enum Way {
    Same(Side),
    Line(LaneOp, Side, Side),
    Flip(Side),
    /// By a number of this width, of which these bits count.
    Shift(VectorOp, Side, Word, Width, u64),
    Select(Side, Side, Side),
    /// By the bits of a number of this width.
    ByBits(Word, Width, Side, Side),
    /// Whether the sign fills the new bits.
    Widen(bool, Value, Lanes),
    Halve(Halving, Value, Lanes),
    Floats(Recipe),
    /// A block size, a table and indices.
    Lookup(Option<u32>, Value, Lanes, Side),
}

pub(super) fn units(width: Width) -> u64
    ensures { result ≡ Lane.units width }
{
    match width {
        Width::W8 => 0x0101_0101_0101_0101,
        Width::W16 => 0x0001_0001_0001_0001,
        Width::W32 => 0x0000_0001_0000_0001,
        Width::W64 => 1,
    }
}

pub(super) fn suits(side: Side, made: Lanes) -> bool
    requires { made.count ≤ 64 }
    ensures { IsTrue result → (width_in side ≡ made.width) × FillsWords made }
{
    side.width() == made.width && made.fills_words()
}

/// How many lines back `is_spread` looks.
const NEAR: usize = 16;

/// Whether the last lines seem to have put one number in each lane. Nothing rests on it.
fn is_spread(out: &Builder, side: Side) -> bool {
    let Side::Lanes(value, _) = side else {
        return true;
    };
    let Source::Pieces(run) = value.source else {
        return false;
    };
    let Some(first) = out.pieces.get(run.first as usize) else {
        return false;
    };
    let mut own = first.reg;
    for &line in out.pending.iter().rev().take(NEAR) {
        match line {
            Inst::Move { dst, src } if dst.id == own.id => match src {
                Word::Reg { reg } => own = reg,
                Word::Imm { .. } => return true,
            },
            Inst::Lanes { op, dst, .. } if dst.id == own.id => {
                return matches!(
                    op,
                    LaneOp::Vector {
                        op: VectorOp::SpreadLow
                    }
                );
            }
            _ => {}
        }
    }
    false
}

pub(super) fn for_value(out: &Builder, recipe: Recipe, made: Lanes) -> Option<Way>
    requires { made.count ≤ 64 }
    ensures { IfSome result λ way. IsValueWay made recipe way × FillsWords made }
{
    match recipe {
        Recipe::Same(source) if suits(source, made) => Some(Way::Same(source)),
        Recipe::Unary(UnaryOp::Not, Scalar::Int(int), source)
            if suits(source, made) && int.width == made.width => Some(Way::Flip(source)),
        Recipe::Unary(UnaryOp::Abs(Mode::Wrapping), Scalar::Int(int), source)
            if suits(source, made) && int.width == made.width => magnitude(int, source),
        Recipe::Binary(op, Scalar::Int(int), left, right)
            if suits(left, made) && int.width == made.width => binary(out, op, int, left, right),
        Recipe::Cast(mode, Scalar::Int(from), Scalar::Int(to), source) => casts::way(
            mode, from, to, source, made,
        ),
        _ => None,
    }
}

/// No line takes the magnitude of a whole word.
fn magnitude(int: Int, source: Side) -> Option<Way>
    ensures {
        IfSome result λ way.
          (way ≡ Way.Line (LaneOp.Vector VectorOp.Magnitude) source source) × (int.signed ≡ true)
    }
{
    if !int.signed || int.width == Width::W64 {
        return None;
    }
    let op = VectorOp::Magnitude;
    Some(Way::Line(LaneOp::Vector { op }, source, source))
}

fn binary(out: &Builder, op: BinaryOp, int: Int, left: Side, right: Side) -> Option<Way>
    ensures {
        (made : _)
        → (width_in left ≡ made.width) × (int.width ≡ made.width) × FillsWords made
        → IfSome result λ way.
          IsValueWay made (Recipe.Binary op (Scalar.Int int) left right) way × FillsWords made
    }
{
    if let Side::Scalar(amount, width) = right
        && let Some(shift) = shift(op, int)
    {
        return Some(Way::Shift(shift, left, amount, width, int.last_bit()));
    }
    if right.width() != int.width {
        return None;
    }
    // Bytes shift together only by one count.
    if let Some(by) = each_shift(op, int)
        && (int.width != Width::W8 || is_spread(out, right))
    {
        return Some(Way::Line(LaneOp::Each { op: by }, left, right));
    }
    Some(Way::Line(direct(op, int)?, left, right))
}

fn each_shift(op: BinaryOp, int: Int) -> Option<BinOp>
    ensures { result ≡ each_shift op int }
{
    match op {
        BinaryOp::Shl(Mode::Strict | Mode::Wrapping) => Some(BinOp::Shl),
        BinaryOp::Shr(Mode::Strict | Mode::Wrapping) if int.signed => Some(BinOp::Sar),
        BinaryOp::Shr(Mode::Strict | Mode::Wrapping) => Some(BinOp::Shr),
        _ => None,
    }
}

fn shift(op: BinaryOp, int: Int) -> Option<VectorOp>
    ensures { result ≡ shift op int }
{
    match op {
        BinaryOp::Shl(Mode::Strict | Mode::Wrapping) => Some(VectorOp::Shl),
        BinaryOp::Shr(Mode::Strict | Mode::Wrapping) if int.signed => Some(VectorOp::Sar),
        BinaryOp::Shr(Mode::Strict | Mode::Wrapping) => Some(VectorOp::Shr),
        _ => None,
    }
}

pub(super) fn direct(op: BinaryOp, int: Int) -> Option<LaneOp>
    ensures { result ≡ direct op int }
{
    match op {
        BinaryOp::Add(Mode::Saturating) => Some(LaneOp::Vector {
            op: if int.signed {
                VectorOp::AddClampedSigned
            } else {
                VectorOp::AddClamped
            },
        }),
        BinaryOp::Sub(Mode::Saturating) => Some(LaneOp::Vector {
            op: if int.signed {
                VectorOp::SubClampedSigned
            } else {
                VectorOp::SubClamped
            },
        }),
        BinaryOp::Add(Mode::Strict | Mode::Wrapping) => Some(LaneOp::Each { op: BinOp::Add }),
        BinaryOp::Sub(Mode::Strict | Mode::Wrapping) => Some(LaneOp::Each { op: BinOp::Sub }),
        BinaryOp::Mul(Mode::Strict | Mode::Wrapping) => Some(LaneOp::Each { op: BinOp::Mul }),
        BinaryOp::BitAnd => Some(LaneOp::Each { op: BinOp::And }),
        BinaryOp::BitOr => Some(LaneOp::Each { op: BinOp::Or }),
        BinaryOp::BitXor => Some(LaneOp::Each { op: BinOp::Xor }),
        BinaryOp::Min(_) => Some(LaneOp::Choose {
            cond: if int.signed { Cond::Slt } else { Cond::Ult },
        }),
        BinaryOp::Max(_) => Some(LaneOp::Choose {
            cond: if int.signed { Cond::Sgt } else { Cond::Ugt },
        }),
        _ => None,
    }
}

pub(super) fn for_test(recipe: Recipe, made: Lanes) -> Option<Way>
    requires { made.count ≤ 64 }
    ensures { IfSome result λ way. IsTestWay made recipe way × FillsWords made }
{
    let Recipe::Binary(op, Scalar::Int(int), left, right) = recipe else {
        return None;
    };
    if !suits(left, made) || !suits(right, made) || int.width != made.width {
        return None;
    }
    let cond = condition(op, int.signed)?;
    Some(Way::Line(LaneOp::Test { cond }, left, right))
}

pub(crate) fn line(
    out: &mut Builder,
    class: Class,
    op: LaneOp,
    w: Width,
    lhs: Word,
    rhs: Word,
) -> Word
    requires { Has out.old lhs × Has out.old rhs }
    ensures value {
        GivesIn out.old out.new result
          (λ _ _. true)
          λ world regs. Lane.result (floats_of world) op w (operand regs lhs) (operand regs rhs)
    }
    ensures exists { Makes out.old out.new result }
{
    let dst = out.next_register();
    word(out.define(
        class,
        Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        },
    ))
}

/// A number gets a register, so that a loop sets it once.
pub(super) fn in_lanes(out: &mut Builder, pair: Long) -> Long
    requires { HasLong out.old pair }
    ensures value { Repeats out.old out.new pair result }
    ensures exists { MakesLong out.old out.new result }
{
    let low = out.in_class(Class::Float, pair.low);
    let high = out.in_class(Class::Float, pair.high);
    Long { low, high }
}

/// The count of a shift is no vector.
fn second_of(out: &mut Builder, op: LaneOp, pair: Long) -> Long
    requires { HasLong out.old pair }
    ensures value { Repeats out.old out.new pair result }
    ensures exists { MakesLong out.old out.new result }
{
    match op {
        LaneOp::Vector {
            op: VectorOp::Shl | VectorOp::Shr | VectorOp::Sar,
        } => pair,
        _ => in_lanes(out, pair),
    }
}

pub(super) fn both(out: &mut Builder, op: LaneOp, w: Width, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value { Both out.old out.new op w left right result }
    ensures exists { MakesLong out.old out.new result }
{
    // A 0 on the left stays a number, by which selection knows a test of signs.
    let second = second_of(out, op, right);
    let low = line(out, Class::Float, op, w, left.low, second.low);
    let high = line(out, Class::Float, op, w, left.high, second.high);
    Long { low, high }
}

/// The shift by a count in each lane that takes the place of this line, where lanes this wide have
/// one.
fn by_lane(op: LaneOp, w: Width) -> Option<VectorOp>
    ensures { IfSome result (ShiftsByLane op) }
{
    match (op, w) {
        (_, Width::W8) => None,
        (LaneOp::Each { op: BinOp::Shl }, _) => Some(VectorOp::ShlBy),
        (LaneOp::Each { op: BinOp::Shr }, _) => Some(VectorOp::ShrBy),
        (LaneOp::Each { op: BinOp::Sar }, Width::W16 | Width::W32) => Some(VectorOp::SarBy),
        _ => None,
    }
}

/// The word with the number of a lane's last bit in each lane.
fn last_bits(width: Width) -> u64
    ensures { result ≡ hbits (Number_width_ width) * Lane.units width }
{
    match width {
        Width::W8 => 0x0707_0707_0707_0707,
        Width::W16 => 0x000f_000f_000f_000f,
        Width::W32 => 0x0000_001f_0000_001f,
        Width::W64 => 0x3f,
    }
}

fn lacks_signed_shift(op: LaneOp, w: Width) -> bool
    ensures { IsTrue result → op ≡ LaneOp.Each BinOp.Sar }
{
    matches!(
        (op, w),
        (LaneOp::Each { op: BinOp::Sar }, Width::W8 | Width::W64)
    )
}

/// Like `both`. Where no line shifts signed lanes right, negative ones are flipped before and after
/// a shift that brings in zeros.
fn lanewise(out: &mut Builder, op: LaneOp, w: Width, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value { Both out.old out.new op w left right result }
    ensures exists { MakesLong out.old out.new result }
{
    if !lacks_signed_shift(op, w) {
        return counted(out, op, w, left, right);
    }
    let negative = LaneOp::Test { cond: Cond::Sgt };
    let flip = LaneOp::Each { op: BinOp::Xor };
    let signs = both(out, negative, w, twice(number(0)), left);
    let flipped = both(out, flip, w, left, signs);
    let shifted = counted(out, LaneOp::Each { op: BinOp::Shr }, w, flipped, right);
    both(out, flip, w, shifted, signs)
}

/// Like `both`. A shift by lane takes its counts whole, so they are cut to the width first.
fn counted(out: &mut Builder, op: LaneOp, w: Width, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value { Both out.old out.new op w left right result }
    ensures exists { MakesLong out.old out.new result }
{
    let Some(by) = by_lane(op, w) else {
        return both(out, op, w, left, right);
    };
    let mask = number(last_bits(w));
    let counts = both(out, LaneOp::Each { op: BinOp::And }, w, right, twice(mask));
    both(out, LaneOp::Vector { op: by }, w, left, counts)
}

pub(super) fn twice(bits: Word) -> Long
    ensures { (result.low ≡ bits) × (result.high ≡ bits) }
{
    Long {
        low: bits,
        high: bits,
    }
}

fn spread(out: &mut Builder, lane: Word, w: Width) -> Long
    requires { Has out.old lane }
    ensures value {
        (total index : _)
        → Yields out.old out.new
            (λ world regs. Shows world regs (Side.Scalar lane w))
            λ _ regs bits. IsPair regs w total index bits result
    }
    ensures exists { MakesLong out.old out.new result }
{
    if let Word::Imm { bits } = lane {
        return twice(number(bits.wrapping_mul(units(w))));
    }
    let (first, second) = (VectorOp::SpreadLow, VectorOp::SpreadHigh);
    let low = line(
        out,
        Class::Float,
        LaneOp::Vector { op: first },
        w,
        lane,
        lane,
    );
    let high = line(
        out,
        Class::Float,
        LaneOp::Vector { op: second },
        w,
        lane,
        lane,
    );
    Long { low, high }
}

pub(super) fn word_at(out: &mut Builder, value: Value, lanes: Lanes, index: u32) -> Word
    requires { HasSide out.old (Side.Lanes value lanes) × (index ≤ 256) }
    ensures value {
        FillsWords lanes
        → Yields out.old out.new
            (λ world regs. Shows world regs (Side.Lanes value lanes))
            λ _ regs bits. IsWord lanes.width lanes.count index bits (operand regs result)
    }
    ensures exists { Makes out.old out.new result }
{
    if index * 8 + 8 > lanes.size() {
        return number(0);
    }
    value::read(out, value.slice(index * 8, 8), Class::Float)
}

/// The words `index` and `index + 1`. Those past the end are zero.
pub(super) fn pair_at(out: &mut Builder, side: Side, index: u32) -> Long
    requires { HasSide out.old side × (index < 256) }
    ensures value {
        (made : _)
        → suits made side × FillsWords made
        → Yields out.old out.new
            (λ world regs. Shows world regs side)
            λ _ regs bits. IsPair regs made.width made.count index bits result
    }
    ensures exists { MakesLong out.old out.new result }
{
    match side {
        Side::Lanes(value, lanes) => {
            let low = word_at(out, value, lanes, index);
            let high = word_at(out, value, lanes, index + 1);
            Long { low, high }
        }
        Side::Scalar(lane, width) => spread(out, lane, width),
    }
}

fn in_pair(out: &mut Builder, way: Way, made: Lanes, index: u32) -> Long
    requires { HasWay out.old way × (index < 64) }
    ensures value {
        Suits made way × FillsWords made × (index % 2 ≡ 0)
        → Yields out.old out.new
            (λ world regs. ShowsWay world regs way)
            λ world regs it.
              IsPair regs made.width made.count index
                (made_by (floats_of world) way made.width it)
                result
    }
    ensures exists { MakesLong out.old out.new result }
{
    let w = made.width;
    match way {
        Way::Same(source) => pair_at(out, source, index),
        Way::Line(op, left, right) => {
            let first = pair_at(out, left, index);
            let second = pair_at(out, right, index);
            lanewise(out, op, w, first, second)
        }
        Way::Flip(source) => {
            let own = pair_at(out, source, index);
            both(
                out,
                LaneOp::Each { op: BinOp::Xor },
                w,
                own,
                twice(number(u64::MAX)),
            )
        }
        Way::Shift(op, source, amount, _, counted) => {
            let own = pair_at(out, source, index);
            let by = out.binary(BinOp::And, Size::S32, amount, number(counted));
            both(out, LaneOp::Vector { op }, w, own, twice(by))
        }
        Way::Select(mask, on_true, on_false) => {
            let flags = pair_at(out, mask, index);
            let first = pair_at(out, on_true, index);
            let second = pair_at(out, on_false, index);
            blend(out, w, flags, first, second)
        }
        Way::ByBits(flags, _, on_true, on_false) => {
            let ones = bits::masks(out, flags, w, index);
            let first = pair_at(out, on_true, index);
            let second = pair_at(out, on_false, index);
            blend(out, w, ones, first, second)
        }
        Way::Widen(signs, value, lanes) => casts::widened(out, signs, value, lanes, w, index),
        Way::Halve(how, value, lanes) => casts::halved(out, how, value, lanes, w, index),
        Way::Floats(recipe) => floats::in_pair(out, recipe, made, index),
        Way::Lookup(block, value, lanes, by) => lookups::in_pair(
            out, block, value, lanes, by, made, index,
        ),
    }
}

pub(super) fn blend(out: &mut Builder, w: Width, flags: Long, first: Long, second: Long) -> Long
    requires { HasLong out.old flags × HasLong out.old first × HasLong out.old second }
    ensures value { Blends out.old out.new w flags first second result }
    ensures exists { MakesLong out.old out.new result }
{
    let ones = both(
        out,
        LaneOp::Test { cond: Cond::Sgt },
        w,
        twice(number(0)),
        flags,
    );
    let kept = both(out, LaneOp::Each { op: BinOp::And }, w, ones, first);
    let others = both(
        out,
        LaneOp::Vector {
            op: VectorOp::AndNot,
        },
        w,
        ones,
        second,
    );
    both(out, LaneOp::Each { op: BinOp::Or }, w, kept, others)
}

pub(super) fn each_word(out: &mut Builder, way: Way, made: Lanes) -> Vec<Part>
    requires { HasWay out.old way × IsSound out.old × (made.count ≤ 64) }
    ensures value {
        Suits made way × FillsWords made
        → MakesWords out.old out.new made result
            (λ world regs. ShowsWay world regs way)
            λ world. made_by (floats_of world) way made.width
    }
    ensures exists { Grows out.old out.new × HasEachPart out.new result }
{
    let (mut parts, count) = (Vec::new(), made.size() / 8);
    let mut index: u32 = 0;
    while index < count {
        let pair = in_pair(out, way, made, index);
        parts.push(part(out, Class::Float, index * 8, 8, pair.low));
        index += 1;
        if index < count {
            parts.push(part(out, Class::Float, index * 8, 8, pair.high));
            index += 1;
        }
    }
    parts
}

pub(super) fn top_bits(out: &mut Builder, value: Value, lanes: Lanes) -> Word
    requires { HasSide out.old (Side.Lanes value lanes) }
    ensures value {
        lanes.count * bytes_in lanes.width % 16 ≡ 0
        → YieldsWord out.old out.new result
            (λ world regs. Shows world regs (Side.Lanes value lanes))
            λ _. top_bits lanes.width lanes.count
    }
    ensures exists { Makes out.old out.new result }
{
    let (mut bits, count) = (number(0), lanes.size() / 8);
    let mut index: u32 = 0;
    while index < count {
        let pair = pair_at(out, Side::Lanes(value, lanes), index);
        let op = LaneOp::Vector { op: VectorOp::Tops };
        let own = line(out, Class::Int, op, lanes.width, pair.low, pair.high);
        let before = index * 8 / bytes_in(lanes.width);
        let placed = out.whole(BinOp::Shl, own, number(before as u64));
        bits = out.whole(BinOp::Or, bits, placed);
        index += 2;
    }
    bits
}

pub(super) fn top_bits_of_word(out: &mut Builder, value: Value, lanes: Lanes) -> Word
    requires { HasSide out.old (Side.Lanes value lanes) }
    ensures value {
        lanes.count * bytes_in lanes.width ≡ 8
        → YieldsWord out.old out.new result
            (λ world regs. Shows world regs (Side.Lanes value lanes))
            λ _. top_bits lanes.width lanes.count
    }
    ensures exists { Makes out.old out.new result }
{
    let only = word_at(out, value, lanes, 0);
    let op = LaneOp::Vector { op: VectorOp::Tops };
    line(out, Class::Int, op, lanes.width, only, number(0))
}
