// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the processor has for each operation on lanes.

ghost { from Rattle.x64.types use vector-LaneOp as XLaneOp, vector-Whole as Whole };
ghost {
  from Rattle.x64_select.specs.Ways use
    choose, each, floats, pick, shift_and, shift_by, test, vector, way_of
};
ghost { from Rattle.x64_select.types use vectors-ways-Way as Way };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.Lanes use arithmetic, comparison };

use machine::{Float, FloatUn, Width};
use mid::{BinOp, Cond, FloatCond, FloatOp, LaneOp, VectorOp};
use select_base::joints::Choice;
use x64::{FloatLaneOp, PackedOp, ShiftOp, Whole};
use x64_support::has_whole;

/// How selection does an operation on lanes.
#[derive(Clone, Copy)]
pub enum Way {
    /// The instruction does it in the low words and in the high words.
    Wordwise { by: Whole },
    Shift { op: ShiftOp },
    ShiftAnd { op: ShiftOp, count: u8 },
    ZipLow,
    ZipHigh,
    /// The instruction makes one word of the two words of each register.
    Pack { op: PackedOp },
    Narrow,
    Pick { lanes: Choice },
    Tops,
    /// The lanes of the first word that are at least those of the second.
    AtLeast,
    Lookup { high: bool },
    Slide { skip: u8 },
    /// A shift of lanes of 16 bits by lane, as shifts of lanes of 32.
    ShiftHalves { op: ShiftOp },
    /// The instruction makes two words of one, of which this is the low one or the high one.
    ExtendLow { by: Whole },
    ExtendHigh { by: Whole },
    /// The whole product of the low signed lanes of 32 bits, or of the high ones.
    LongLow,
    LongHigh,
    /// The instruction makes one word of the two words of one register.
    Halve { op: PackedOp },
    /// No instruction does it, and the set leaves it out.
    Missing,
}

fn lanewise(op: x64::LaneOp, w: Width) -> Way
    ensures { result ≡ Way.Wordwise (Whole.Lanes op w) }
{
    let by = Whole::Lanes { op, w };
    Way::Wordwise { by }
}

fn packed(op: PackedOp) -> Way
    ensures { result ≡ Way.Wordwise (Whole.Packed op) }
{
    let by = Whole::Packed { op };
    Way::Wordwise { by }
}

fn floats(op: FloatLaneOp, w: Width) -> Way
    ensures { result ≡ floats op w }
{
    let f = match w {
        Width::W8 | Width::W16 => return Way::Missing,
        Width::W32 => Float::F32,
        Width::W64 => Float::F64,
    };
    let by = Whole::Floats { op, f };
    Way::Wordwise { by }
}

fn each(op: BinOp, w: Width) -> Way
    ensures { result ≡ each op w }
{
    match op {
        BinOp::Add => lanewise(x64::LaneOp::Add, w),
        BinOp::Sub => lanewise(x64::LaneOp::Sub, w),
        BinOp::Mul if w != Width::W8 => lanewise(x64::LaneOp::Mul, w),
        BinOp::MulHigh if w == Width::W16 => packed(PackedOp::Pmulhuw),
        BinOp::And => packed(PackedOp::Andps),
        BinOp::Or => packed(PackedOp::Orps),
        BinOp::Xor => packed(PackedOp::Xorps),
        _ => Way::Missing,
    }
}

fn test(cond: Cond, w: Width) -> Way
    ensures { result ≡ test cond w }
{
    match cond {
        Cond::Eq => lanewise(x64::LaneOp::Eq, w),
        Cond::Sgt => lanewise(x64::LaneOp::Gt, w),
        Cond::Uge if w != Width::W64 => Way::AtLeast,
        _ => Way::Missing,
    }
}

fn choose(cond: Cond, w: Width) -> Way
    ensures { result ≡ choose cond w }
{
    match cond {
        Cond::Ult => lanewise(x64::LaneOp::MinUnsigned, w),
        Cond::Ugt => lanewise(x64::LaneOp::MaxUnsigned, w),
        Cond::Slt => lanewise(x64::LaneOp::MinSigned, w),
        Cond::Sgt => lanewise(x64::LaneOp::MaxSigned, w),
        _ => Way::Missing,
    }
}

fn arithmetic(op: FloatOp) -> FloatLaneOp
    ensures { result ≡ arithmetic op }
{
    match op {
        FloatOp::Add => FloatLaneOp::Add,
        FloatOp::Sub => FloatLaneOp::Sub,
        FloatOp::Mul => FloatLaneOp::Mul,
        FloatOp::Div => FloatLaneOp::Div,
        FloatOp::Of { op } => FloatLaneOp::Of { op },
    }
}

fn comparison(cond: FloatCond) -> FloatLaneOp
    ensures { result ≡ comparison cond }
{
    match cond {
        FloatCond::Eq => FloatLaneOp::Eq,
        FloatCond::Ne => FloatLaneOp::Ne,
        FloatCond::Lt => FloatLaneOp::Lt,
        FloatCond::Le => FloatLaneOp::Le,
    }
}

fn pack(op: PackedOp) -> Way
    ensures { result ≡ Way.Pack op }
{
    Way::Pack { op }
}

fn shift_by(op: ShiftOp, w: Width) -> Way
    ensures { result ≡ shift_by op w }
{
    let by = Whole::ShiftBy { op, w };
    Way::Wordwise { by }
}

fn extending(w: Width) -> Whole
    ensures { result ≡ Whole.Lanes XLaneOp.Extend w }
{
    let op = x64::LaneOp::Extend;
    Whole::Lanes { op, w }
}

const OF_FLOATS: Whole = Whole::Packed {
    op: PackedOp::Cvtps2pd,
};

const OF_INTS: Whole = Whole::Packed {
    op: PackedOp::Cvtdq2pd,
};

fn vector(op: VectorOp, w: Width) -> Way
    ensures { result ≡ vector op w }
{
    match op {
        VectorOp::AndNot => packed(PackedOp::Andnps),
        VectorOp::Shl if w != Width::W8 => Way::Shift { op: ShiftOp::Shl },
        VectorOp::Shr if w != Width::W8 => Way::Shift { op: ShiftOp::Shr },
        VectorOp::Sar if w == Width::W16 || w == Width::W32 => Way::Shift { op: ShiftOp::Sar },
        VectorOp::ZipLow if w != Width::W64 => Way::ZipLow,
        VectorOp::ZipHigh if w != Width::W64 => Way::ZipHigh,
        VectorOp::Pack if w == Width::W8 => pack(PackedOp::Packuswb),
        VectorOp::Pack if w == Width::W16 => pack(PackedOp::Packusdw),
        VectorOp::PackSigned if w == Width::W8 => pack(PackedOp::Packsswb),
        VectorOp::PackSigned if w == Width::W16 => pack(PackedOp::Packssdw),
        VectorOp::Narrow if w == Width::W32 => Way::Narrow,
        VectorOp::MulWide => packed(PackedOp::Pmuludq),
        VectorOp::MulAdd => packed(PackedOp::Pmaddwd),
        VectorOp::SumAbs => packed(PackedOp::Psadbw),
        VectorOp::Tops => Way::Tops,
        VectorOp::IntToFloat => packed(PackedOp::Cvtdq2ps),
        VectorOp::ShlBy if w == Width::W16 => Way::ShiftHalves { op: ShiftOp::Shl },
        VectorOp::ShrBy if w == Width::W16 => Way::ShiftHalves { op: ShiftOp::Shr },
        VectorOp::SarBy if w == Width::W16 => Way::ShiftHalves { op: ShiftOp::Sar },
        VectorOp::ShlBy if w == Width::W32 || w == Width::W64 => shift_by(ShiftOp::Shl, w),
        VectorOp::ShrBy if w == Width::W32 || w == Width::W64 => shift_by(ShiftOp::Shr, w),
        VectorOp::SarBy if w == Width::W32 || w == Width::W64 => shift_by(ShiftOp::Sar, w),
        VectorOp::AddClamped => lanewise(x64::LaneOp::AddClamped, w),
        VectorOp::SubClamped => lanewise(x64::LaneOp::SubClamped, w),
        VectorOp::AddClampedSigned => lanewise(x64::LaneOp::AddClampedSigned, w),
        VectorOp::SubClampedSigned => lanewise(x64::LaneOp::SubClampedSigned, w),
        VectorOp::ExtendLow if w != Width::W64 => Way::ExtendLow { by: extending(w) },
        VectorOp::ExtendHigh if w != Width::W64 => Way::ExtendHigh { by: extending(w) },
        VectorOp::WidenFloatLow => Way::ExtendLow { by: OF_FLOATS },
        VectorOp::WidenFloatHigh => Way::ExtendHigh { by: OF_FLOATS },
        VectorOp::IntToDoubleLow => Way::ExtendLow { by: OF_INTS },
        VectorOp::IntToDoubleHigh => Way::ExtendHigh { by: OF_INTS },
        VectorOp::NarrowFloats => Way::Halve {
            op: PackedOp::Cvtpd2ps,
        },
        VectorOp::MulLongLow if w == Width::W32 => Way::LongLow,
        VectorOp::MulLongHigh if w == Width::W32 => Way::LongHigh,
        VectorOp::SpreadLow => Way::ExtendLow {
            by: Whole::Spread { w },
        },
        VectorOp::SpreadHigh => Way::ExtendHigh {
            by: Whole::Spread { w },
        },
        VectorOp::MulAddBytes => packed(PackedOp::Pmaddubsw),
        VectorOp::DoublesToInts => Way::Halve {
            op: PackedOp::Cvttpd2dq,
        },
        VectorOp::MulHighSigned if w == Width::W16 => packed(PackedOp::Pmulhw),
        VectorOp::Magnitude => lanewise(x64::LaneOp::Magnitude, w),
        VectorOp::FloatToInt if w == Width::W32 => packed(PackedOp::Cvttps2dq),
        _ => Way::Missing,
    }
}

fn pick(low: u8, high: u8) -> Way
    ensures { result ≡ pick low high }
{
    if low < 4 && high < 4 {
        let lanes = Choice { low, high };
        Way::Pick { lanes }
    } else {
        Way::Missing
    }
}

fn shift_and(left: bool, count: u8, w: Width) -> Way
    ensures { result ≡ shift_and left count w }
{
    let op = if left { ShiftOp::Shl } else { ShiftOp::Shr };
    match w {
        Width::W8 => Way::Missing,
        _ => Way::ShiftAnd { op, count },
    }
}

pub fn way_of(op: LaneOp, w: Width) -> Way
    ensures { result ≡ way_of op w }
{
    match op {
        LaneOp::Each { op } => each(op, w),
        LaneOp::Test { cond } => test(cond, w),
        LaneOp::Float { op } => floats(arithmetic(op), w),
        LaneOp::FloatTest { cond } => floats(comparison(cond), w),
        LaneOp::Vector { op } => vector(op, w),
        LaneOp::Pick { low, high } => pick(low, high),
        LaneOp::ShiftAnd { left, count } => shift_and(left, count, w),
        LaneOp::Choose { cond } => choose(cond, w),
        LaneOp::Lookup { high } if w == Width::W8 => Way::Lookup { high },
        LaneOp::Lookup { .. } => Way::Missing,
        LaneOp::Slide { skip } if w == Width::W64 && skip < 8 => Way::Slide { skip },
        LaneOp::Slide { .. } => Way::Missing,
        LaneOp::FloatChoose { greater: false } => floats(FloatLaneOp::Min, w),
        LaneOp::FloatChoose { greater: true } => floats(FloatLaneOp::Max, w),
        LaneOp::Lowest { .. } => Way::Missing,
    }
}

pub fn has_way(op: LaneOp, w: Width) -> bool {
    match way_of(op, w) {
        Way::Wordwise {
            by: Whole::Floats {
                op: FloatLaneOp::Of { op: FloatUn::Round },
                ..
            },
        } => false,
        Way::Wordwise { by } => has_whole(by),
        Way::Pack { op } => has_whole(Whole::Packed { op }),
        Way::AtLeast => {
            let op = x64::LaneOp::MaxUnsigned;
            has_whole(Whole::Lanes { op, w })
        }
        Way::ExtendLow { by } | Way::ExtendHigh { by } => has_whole(by),
        Way::Missing => false,
        _ => true,
    }
}
