// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on lanes: of one line, and of two lines that write the words of one register.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Width, Width as Width__ };
ghost { from Rattle.mid.types use Inst as MidInst, LaneOp, Operand, VectorOp };
ghost { from Rattle.select_base.specs.Joints use Four, PickingOk, SidesOk };
ghost { from Rattle.select_base.specs.Views use OperandOk, RegOk };
ghost {
  from Rattle.select_base.specs.Words use HasAll, InUse, Picked, PickedOf, Together, bits_of
};
ghost { from Rattle.selected.specs.Steps use word_of };
ghost { from Rattle.x64.specs.Packed use packed_val };
ghost { from Rattle.x64.types use vector-PackedOp as PackedOp };
ghost { from Rattle.x64_select.specs.At use LineSelected, Ready as Ready_ };
ghost { from Rattle.x64_select.specs.Ways use at_least_val };
ghost {
  from Rattle.x64_select.specs.Words use
    Even, Extended, Halved, One, Prep, ShiftedBy, Shuffled, Two, result_of
};
ghost { from Rattle.x64_select_theory.specs.Chip use chip };
ghost {
  from Rattle.x64_select_theory.specs.Lemmas.Rules.ByLane use even_val, halves_val, moved16, odd_val
};
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.Lanes use shifted_by };
ghost { from RattleLemmas.Widths use bits };

use crate::cx;
use crate::cx::Cx;
use crate::vectors::ways::{Way, way_of};
use crate::vectors::words;
use ids::Class;
use machine::{Vreg, Width};
use mid::{LaneOp, Operand, Reg};
use mid_func::operand;
use refusal::Refusal;
use select_base::chip::Halves;
use select_base::cx::class;
use select_base::joints::{Choice, Picking, Sides};
use select_base::lookups::lookup_of;
use select_base::words::{is_high, one, two};
use x64::{Op, PackedOp, ShiftOp, Whole};

/// The order of `pshufd` that brings the low halves of both words to the low word.
const LOW_HALVES: u8 = 0x08;

fn shifted(cx: &mut Cx, op: ShiftOp, w: Width, src: Vreg, by: Operand) -> Vreg
    requires { Ready_ cx.old }
    ensures {
        Prep cx.old cx.new (λ u v v'.
          (n : ℕ) × (by ≡ Operand.Imm n)
          × (n < 64)
          × HasAll result (shifted_by op w n (bits_of src v)) v')
    }
{
    let dst = cx.fresh_xmm();
    match by {
        Operand::Imm { bits } if bits < 64 => {
            let count = bits as u8;
            cx.op(Op::ShiftLanes {
                op,
                w,
                dst,
                src,
                count,
            });
        }
        _ => cx.refuse(Refusal::Internal),
    }
    dst
}

/// The lanes of `src` moved by a number, or by the word of a register.
fn counted(cx: &mut Cx, op: ShiftOp, w: Width, src: Vreg, by: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old by }
    ensures { ShiftedBy cx.old cx.new result op w src by }
{
    if op != ShiftOp::Rol {
        if let Operand::Reg { .. } = by {
            let count = one(cx, by);
            return words::apply(cx, Whole::ShiftAll { op, w }, src, count);
        }
    }
    shifted(cx, op, w, src, by)
}

fn shifted_and(cx: &mut Cx, op: ShiftOp, w: Width, count: u8, src: Vreg, mask: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures {
        Prep cx.old cx.new (λ u v v'.
          InUse mask v
          → HasAll result
              (packed_val PackedOp.Andps (shifted_by op w count (bits_of src v)) (bits_of mask v))
              v')
    }
{
    let moved = shifted(cx, op, w, src, operand::imm(count as u64));
    let op = PackedOp::Andps;
    words::apply(cx, Whole::Packed { op }, moved, mask)
}

/// A register whose words are `ZipLow` and `ZipHigh` of the operands.
fn zipped(cx: &mut Cx, w: Width, of: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old of × (bits (width w) ≤ 32) }
    ensures {
        Two cx.old cx.new result
          (result_of (LaneOp.Vector VectorOp.ZipLow) w of)
          (result_of (LaneOp.Vector VectorOp.ZipHigh) w of)
    }
{
    if let Operand::Reg { reg: a } = of.lhs {
        if let Operand::Reg { reg: b } = of.rhs {
            if class(cx.f, a) == Class::High && class(cx.f, b) == Class::High {
                let op = x64::LaneOp::UnpackHigh;
                let first = cx.use_high(a);
                let second = cx.use_high(b);
                return words::apply(cx, Whole::Lanes { op, w }, first, second);
            }
        }
    }
    let op = x64::LaneOp::UnpackLow;
    let first = one(cx, of.lhs);
    let second = one(cx, of.rhs);
    words::apply(cx, Whole::Lanes { op, w }, first, second)
}

/// A register with the two words that the instruction makes of one in a register.
fn applied(cx: &mut Cx, by: Whole, word: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures { Extended cx.old cx.new result by word }
{
    let src = one(cx, word);
    words::apply(cx, by, src, src)
}

/// The same, where a lane that is repeated may be read from memory.
fn extended(cx: &mut Cx, by: Whole, word: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures { Extended cx.old cx.new result by word }
{
    let Whole::Spread { w } = by else {
        return applied(cx, by, word);
    };
    if let Some(order) = words::repeating(w) {
        return words::spread(cx, w, order, word);
    }
    if !cx.s.spreads_floats {
        return applied(cx, by, word);
    }
    if let Some(all) = words::broadcast(cx, w, word) {
        return all;
    }
    applied(cx, by, word)
}

/// A register with the word that the instruction makes of the two operands.
fn halved(cx: &mut Cx, op: PackedOp, of: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old of }
    ensures { Halved cx.old cx.new result op of }
{
    let both = two(cx, of.lhs, of.rhs);
    words::apply(cx, Whole::Packed { op }, both, both)
}

fn narrowed(cx: &mut Cx, of: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old of }
    ensures { One cx.old cx.new result (result_of (LaneOp.Vector VectorOp.Narrow) Width.W32 of) }
{
    let both = two(cx, of.lhs, of.rhs);
    words::shuffled(cx, both, LOW_HALVES)
}

/// The order of `pshufd` for these lanes.
fn order(low: Choice, high: Choice) -> u8
    requires { Four low × Four high }
    ensures { result ≡ low.low + 4 * low.high + 16 * high.low + 64 * high.high }
{
    low.low + 4 * low.high + 16 * high.low + 64 * high.high
}

/// These lanes of an operand and itself, as lanes of a register's low word.
fn in_first(lanes: Choice) -> Choice
    ensures { (result.low ≡ lanes.low % 2) × (result.high ≡ lanes.high % 2) × Four result }
{
    Choice {
        low: lanes.low % 2,
        high: lanes.high % 2,
    }
}

/// The same lanes, of a register's high word.
fn in_second(lanes: Choice) -> Choice
    ensures { (result.low ≡ 2 + lanes.low % 2) × (result.high ≡ 2 + lanes.high % 2) × Four result }
{
    Choice {
        low: 2 + lanes.low % 2,
        high: 2 + lanes.high % 2,
    }
}

/// The two choices from a word and itself.
fn picked_within(cx: &mut Cx, word: Operand, low: Choice, high: Choice) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word × Four low × Four high }
    ensures { PickedOf chip cx.old cx.new result (record { lhs = word; rhs = word }) low high }
{
    if let Operand::Reg { reg } = word {
        if class(cx.f, reg) == Class::High {
            let both = cx.use_high(reg);
            return words::shuffled(cx, both, order(in_second(low), in_second(high)));
        }
    }
    let src = one(cx, word);
    words::shuffled(cx, src, order(in_first(low), in_first(high)))
}

/// Whether both words are the low lane of what they choose from.
fn low_lanes(low: Choice, high: Choice) -> bool
    ensures { result ≡ true → Even low × Even high }
{
    low.low % 2 == 0 && low.high % 2 == 0 && high.low % 2 == 0 && high.high % 2 == 0
}

/// The two choices from a word and itself, by one instruction where both are its low lane.
fn picked_same(cx: &mut Cx, word: Operand, low: Choice, high: Choice) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word × Four low × Four high }
    ensures { PickedOf chip cx.old cx.new result (record { lhs = word; rhs = word }) low high }
{
    if low_lanes(low, high) && !is_high(cx.f, word) {
        return picked_low(cx, word, low, high);
    }
    picked_within(cx, word, low, high)
}

/// The same where both are its low lane.
fn picked_low(cx: &mut Cx, word: Operand, low: Choice, high: Choice) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word × Four low × Four high × Even low × Even high }
    ensures { PickedOf chip cx.old cx.new result (record { lhs = word; rhs = word }) low high }
{
    if let Some(both) = words::broadcast(cx, Width::W32, word) {
        return both;
    }
    picked_within(cx, word, low, high)
}

/// A register whose words are the two choices from the lanes of the operands.
pub fn picked(cx: &mut Cx, of: Sides, low: Choice, high: Choice) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old of × Four low × Four high }
    ensures { PickedOf chip cx.old cx.new result of low high }
{
    if operand::same(of.lhs, of.rhs) {
        return picked_same(cx, of.lhs, low, high);
    }
    let both = two(cx, of.lhs, of.rhs);
    words::shuffled(cx, both, order(low, high))
}

/// The same, where each choice is from its own operands.
pub fn picked_apart(cx: &mut Cx, low: Picking, high: Picking) -> Vreg
    requires { Ready_ cx.old × PickingOk cx.old low × PickingOk cx.old high }
    ensures { Picked chip cx.old cx.new result low high }
{
    let first = picked(cx, low.of, low.lanes, low.lanes);
    let second = picked(cx, high.of, high.lanes, high.lanes);
    words::side_by_side(cx, first, second)
}

/// A register with the bytes of the table that those of `at` name.
fn shuffled_bytes(cx: &mut Cx, low: Operand, high: Operand, at: Vreg) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old low × OperandOk cx.old high }
    ensures { Shuffled cx.old cx.new result low high at }
{
    let table = two(cx, low, high);
    let op = PackedOp::Pshufb;
    words::apply(cx, Whole::Packed { op }, table, at)
}

/// A look-up in one half, as one in a table whose other half is 0.
fn in_half(cx: &mut Cx, high: bool, of: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old of }
    ensures { (w : Width) → One cx.old cx.new result (result_of (LaneOp.Lookup high) w of) }
{
    let at = one(cx, of.rhs);
    if high {
        shuffled_bytes(cx, operand::imm(0), of.lhs, at)
    } else {
        shuffled_bytes(cx, of.lhs, operand::imm(0), at)
    }
}

/// A register whose low word is the slide.
fn slid(cx: &mut Cx, skip: u8, of: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old of × (skip < 8) }
    ensures { (w : Width) → One cx.old cx.new result (result_of (LaneOp.Slide skip) w of) }
{
    let both = two(cx, of.lhs, of.rhs);
    words::apply(cx, Whole::Align { skip }, both, both)
}

/// The 16 bytes from the `skip`-th on, of the words of `low` and then `last`.
fn slid_on(cx: &mut Cx, skip: u8, low: Sides, last: Operand) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old low × OperandOk cx.old last × (skip < 8) }
    ensures {
        (w : Width)
        → Two cx.old cx.new result
            (result_of (LaneOp.Slide skip) w low)
            (result_of (LaneOp.Slide skip) w (record { lhs = low.rhs; rhs = last }))
    }
{
    if let Operand::Reg { reg } = low.lhs {
        if class(cx.f, reg) == Class::High {
            let above = two(cx, low.rhs, last);
            let below = cx.use_high(reg);
            return words::apply(cx, Whole::Align { skip: 8 + skip }, above, below);
        }
    }
    if let Operand::Reg { reg } = low.rhs {
        if class(cx.f, reg) == Class::Low {
            let above = two(cx, low.rhs, last);
            let below = two(cx, low.lhs, low.lhs);
            return words::apply(cx, Whole::Align { skip: 8 + skip }, above, below);
        }
    }
    let above = one(cx, last);
    let below = two(cx, low.lhs, low.rhs);
    words::apply(cx, Whole::Align { skip }, above, below)
}

/// A register that holds the two operands. The high word of one register and the low word of
/// another come together by one slide.
fn slide_across(cx: &mut Cx, low: Operand, high: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old low × OperandOk cx.old high }
    ensures { Two cx.old cx.new result (λ u. word_of u low) (λ u. word_of u high) }
{
    let by = Whole::Align { skip: 8 };
    if let Operand::Reg { reg } = low {
        if class(cx.f, reg) == Class::High && !is_high(cx.f, high) {
            let above = one(cx, high);
            let below = cx.use_high(reg);
            return words::apply(cx, by, above, below);
        }
    }
    two(cx, low, high)
}

/// A register that holds the two operands. The high words of two registers come together by one
/// unpack.
pub fn across(cx: &mut Cx, low: Operand, high: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old low × OperandOk cx.old high }
    ensures { Two cx.old cx.new result (λ u. word_of u low) (λ u. word_of u high) }
{
    if let Operand::Reg { reg: a } = low {
        if let Operand::Reg { reg: b } = high {
            if class(cx.f, a) == Class::High && class(cx.f, b) == Class::High {
                let op = x64::LaneOp::UnpackHigh;
                let w = Width::W64;
                let first = cx.use_high(a);
                let second = cx.use_high(b);
                return words::apply(cx, Whole::Lanes { op, w }, first, second);
            }
        }
    }
    slide_across(cx, low, high)
}

/// All ones in each lane where `first` is the greater, as unsigned numbers, or the two are equal.
fn at_least(cx: &mut Cx, w: Width, first: Vreg, second: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures {
        Prep cx.old cx.new (λ u v v'.
          InUse first v
          → InUse second v
          → HasAll result (at_least_val w (bits_of first v) (bits_of second v)) v')
    }
{
    let op = x64::LaneOp::MaxUnsigned;
    let most = words::apply(cx, Whole::Lanes { op, w }, first, second);
    let op = x64::LaneOp::Eq;
    words::apply(cx, Whole::Lanes { op, w }, most, first)
}

fn moved16(cx: &mut Cx, op: ShiftOp, src: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures { Prep cx.old cx.new (λ u v v'. HasAll result (moved16 op (bits_of src v)) v') }
{
    shifted(cx, op, Width::W32, src, operand::imm(16))
}

/// The even lanes of 16 bits, shifted, at the low end of each lane of 32 bits.
fn even_halves(cx: &mut Cx, op: ShiftOp, of: Vreg, by: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures {
        Prep cx.old cx.new (λ u v v'.
          InUse of v → InUse by v → HasAll result (even_val op (bits_of of v) (bits_of by v)) v')
    }
{
    let raised = moved16(cx, ShiftOp::Shl, by);
    let counts = moved16(cx, ShiftOp::Shr, raised);
    let evens = moved16(cx, ShiftOp::Shl, of);
    let wide = Whole::ShiftBy { op, w: Width::W32 };
    let evens = words::apply(cx, wide, evens, counts);
    moved16(cx, ShiftOp::Shr, evens)
}

/// The odd lanes of 16 bits, shifted, at the high end of each lane of 32 bits.
fn odd_halves(cx: &mut Cx, op: ShiftOp, of: Vreg, by: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures {
        Prep cx.old cx.new (λ u v v'.
          InUse of v → InUse by v → HasAll result (odd_val op (bits_of of v) (bits_of by v)) v')
    }
{
    let counts = moved16(cx, ShiftOp::Shr, by);
    let wide = Whole::ShiftBy { op, w: Width::W32 };
    if op == ShiftOp::Shl {
        let lowered = moved16(cx, ShiftOp::Shr, of);
        let odds = words::apply(cx, wide, lowered, counts);
        return moved16(cx, ShiftOp::Shl, odds);
    }
    let moved = words::apply(cx, wide, of, counts);
    let odds = moved16(cx, ShiftOp::Shr, moved);
    moved16(cx, ShiftOp::Shl, odds)
}

/// Each lane of 16 bits, shifted by its count. The even lanes and the odd ones each take a turn in
/// the half of a lane of 32 bits from which what is shifted out cannot come back.
fn shifted_halves(cx: &mut Cx, op: ShiftOp, of: Vreg, by: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures {
        Prep cx.old cx.new (λ u v v'.
          InUse of v → InUse by v → HasAll result (halves_val op (bits_of of v) (bits_of by v)) v')
    }
{
    let evens = even_halves(cx, op, of, by);
    let odds = odd_halves(cx, op, of, by);
    let op = PackedOp::Orps;
    words::apply(cx, Whole::Packed { op }, evens, odds)
}

/// Each lane of 32 bits twice, so that each word of the register begins with one.
fn doubled(cx: &mut Cx, word: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures {
        PickedOf chip cx.old cx.new result
          (record { lhs = word; rhs = word })
          (record { low = 0; high = 0 })
          (record { low = 1; high = 1 })
    }
{
    let of = Sides {
        lhs: word,
        rhs: word,
    };
    picked(
        cx,
        of,
        Choice { low: 0, high: 0 },
        Choice { low: 1, high: 1 },
    )
}

/// The product of the low lanes, and above it that of the high lanes.
fn long_products(cx: &mut Cx, of: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old of }
    ensures {
        Two cx.old cx.new result
          (result_of (LaneOp.Vector VectorOp.MulLongLow) Width__.W32 of)
          (result_of (LaneOp.Vector VectorOp.MulLongHigh) Width__.W32 of)
    }
{
    let by = Whole::Packed {
        op: PackedOp::Pmuldq,
    };
    let first = doubled(cx, of.lhs);
    if operand::same(of.lhs, of.rhs) {
        return words::apply(cx, by, first, first);
    }
    let second = doubled(cx, of.rhs);
    words::apply(cx, by, first, second)
}

/// A register whose low word is the result.
pub fn in_low_word(cx: &mut Cx, op: LaneOp, w: Width, of: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old of }
    ensures { One cx.old cx.new result (result_of op w of) }
{
    match way_of(op, w) {
        Way::Wordwise { by } => {
            if let Some(found) = lookup_of(cx, op, of) {
                let at = one(cx, found.at);
                return shuffled_bytes(cx, found.low, found.high, at);
            }
            let first = one(cx, of.lhs);
            let second = one(cx, of.rhs);
            words::apply(cx, by, first, second)
        }
        Way::Shift { op } => {
            let src = one(cx, of.lhs);
            counted(cx, op, w, src, of.rhs)
        }
        Way::ZipLow => zipped(cx, w, of),
        Way::ZipHigh => {
            let both = zipped(cx, w, of);
            words::high_word(cx, both)
        }
        Way::Halve { op } => halved(cx, op, of),
        Way::LongLow => long_products(cx, of),
        Way::LongHigh => {
            let both = long_products(cx, of);
            words::high_word(cx, both)
        }
        Way::ExtendLow { by } => extended(cx, by, of.rhs),
        Way::ExtendHigh { by } => {
            let both = extended(cx, by, of.rhs);
            words::high_word(cx, both)
        }
        Way::Pack { op } => {
            let both = two(cx, of.lhs, of.rhs);
            words::apply(cx, Whole::Packed { op }, both, both)
        }
        Way::Narrow => narrowed(cx, of),
        Way::Pick { lanes } => picked(cx, of, lanes, lanes),
        Way::ShiftAnd { op, count } => {
            let first = one(cx, of.lhs);
            let second = one(cx, of.rhs);
            shifted_and(cx, op, w, count, first, second)
        }
        Way::Lookup { high } => in_half(cx, high, of),
        Way::Slide { skip } => slid(cx, skip, of),
        Way::ShiftHalves { op } => {
            let first = one(cx, of.lhs);
            let second = one(cx, of.rhs);
            shifted_halves(cx, op, first, second)
        }
        Way::AtLeast => {
            let first = one(cx, of.lhs);
            let second = one(cx, of.rhs);
            at_least(cx, w, first, second)
        }
        Way::Tops | Way::Missing => {
            let none = cx.fresh_xmm();
            cx.refuse(Refusal::Internal);
            none
        }
    }
}

/// The top bits of two words of lanes of 16 bits, by a pack with 0: no instruction reads them.
fn tops_packed(cx: &mut Cx, to: Reg, of: Sides)
    requires { Ready_ cx.old × RegOk cx.old to × SidesOk cx.old of }
    ensures {
        LineSelected cx.old cx.new
          (MidInst.Lanes (LaneOp.Vector VectorOp.Tops) Width__.W16 to of.lhs of.rhs)
    }
{
    let first = two(cx, of.lhs, of.rhs);
    let zero = Operand::Imm { bits: 0 };
    let none = two(cx, zero, zero);
    let by = Whole::Packed {
        op: PackedOp::Packsswb,
    };
    let src = words::apply(cx, by, first, none);
    let dst = cx.def_gpr(to);
    cx.op(Op::Signs {
        w: Width::W8,
        dst,
        src,
    });
}

pub fn tops(cx: &mut Cx, w: Width, to: Reg, of: Sides)
    requires { Ready_ cx.old × RegOk cx.old to × SidesOk cx.old of }
    ensures {
        LineSelected cx.old cx.new (MidInst.Lanes (LaneOp.Vector VectorOp.Tops) w to of.lhs of.rhs)
    }
{
    if w == Width::W16 {
        return tops_packed(cx, to, of);
    }
    let src = two(cx, of.lhs, of.rhs);
    let dst = cx.def_gpr(to);
    cx.op(Op::Signs { w, dst, src });
}

/// A register whose low word is `op` of `low`, and whose high word is `op` of `high`. A shift has
/// one count. For `ZipLow` the high word is `ZipHigh` of the same operands.
pub fn together(cx: &mut Cx, op: LaneOp, w: Width, low: Sides, high: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old low × SidesOk cx.old high }
    ensures { Together chip cx.old cx.new result op w low high }
{
    match way_of(op, w) {
        Way::Wordwise { by } => {
            if let Some(below) = lookup_of(cx, op, low) {
                if let Some(above) = lookup_of(cx, op, high) {
                    if operand::same(below.low, above.low)
                        && operand::same(below.high, above.high)
                    {
                        let at = two(cx, below.at, above.at);
                        return shuffled_bytes(cx, below.low, below.high, at);
                    }
                }
            }
            let first = across(cx, low.lhs, high.lhs);
            let second = across(cx, low.rhs, high.rhs);
            words::apply(cx, by, first, second)
        }
        Way::Shift { op } => {
            let src = across(cx, low.lhs, high.lhs);
            counted(cx, op, w, src, low.rhs)
        }
        Way::ZipLow => zipped(cx, w, low),
        Way::LongLow => long_products(cx, low),
        Way::ExtendLow { by } => extended(cx, by, low.rhs),
        Way::Halve { op } => {
            let first = halved(cx, op, low);
            let second = halved(cx, op, high);
            words::side_by_side(cx, first, second)
        }
        Way::Pack { op } => {
            let first = two(cx, low.lhs, low.rhs);
            let second = two(cx, high.lhs, high.rhs);
            words::apply(cx, Whole::Packed { op }, first, second)
        }
        Way::Narrow => {
            let first = narrowed(cx, low);
            let second = narrowed(cx, high);
            words::side_by_side(cx, first, second)
        }
        Way::ShiftAnd { op, count } => {
            let first = two(cx, low.lhs, high.lhs);
            let second = two(cx, low.rhs, high.rhs);
            shifted_and(cx, op, w, count, first, second)
        }
        Way::AtLeast => {
            let first = two(cx, low.lhs, high.lhs);
            let second = two(cx, low.rhs, high.rhs);
            at_least(cx, w, first, second)
        }
        Way::Lookup { high: first_high } => {
            let first = in_half(cx, first_high, low);
            let second = in_half(cx, !first_high, high);
            words::side_by_side(cx, first, second)
        }
        Way::ShiftHalves { op } => {
            let first = two(cx, low.lhs, high.lhs);
            let second = two(cx, low.rhs, high.rhs);
            shifted_halves(cx, op, first, second)
        }
        Way::Slide { skip } => {
            if operand::same(low.rhs, high.lhs) {
                return slid_on(cx, skip, low, high.rhs);
            }
            let first = slid(cx, skip, low);
            let second = slid(cx, skip, high);
            words::side_by_side(cx, first, second)
        }
        Way::ZipHigh
        | Way::LongHigh
        | Way::ExtendHigh { .. }
        | Way::Pick { .. }
        | Way::Tops
        | Way::Missing => {
            let none = cx.fresh_xmm();
            cx.refuse(Refusal::Internal);
            none
        }
    }
}
