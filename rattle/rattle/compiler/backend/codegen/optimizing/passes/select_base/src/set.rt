// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The set of operations on lanes that the passes may use.

use crate::chip::Joins;
use machine::{FloatUn, Width};
use mid::{BinOp, Cond, FloatCond, FloatOp, LaneOp, LaneSet, VectorOp};
use mid_func::lanes;

pub const WIDTHS: [Width; 4] = [Width::W8, Width::W16, Width::W32, Width::W64];

/// The operations that some processor has. One `Pick`, `ShiftAnd`, `Slide`, `FloatChoose` and
/// `Lookup`, and `Trunc` for the ways of rounding with a place of their own, stand for all of
/// theirs, since a set has one bit for each.
pub const CANDIDATES: [LaneOp; 66] = [
    LaneOp::Each { op: BinOp::Add },
    LaneOp::Each { op: BinOp::Sub },
    LaneOp::Each { op: BinOp::Mul },
    LaneOp::Each { op: BinOp::MulHigh },
    LaneOp::Each { op: BinOp::And },
    LaneOp::Each { op: BinOp::Or },
    LaneOp::Each { op: BinOp::Xor },
    LaneOp::Test { cond: Cond::Eq },
    LaneOp::Test { cond: Cond::Uge },
    LaneOp::Test { cond: Cond::Sgt },
    LaneOp::Float { op: FloatOp::Add },
    LaneOp::Float { op: FloatOp::Sub },
    LaneOp::Float { op: FloatOp::Mul },
    LaneOp::Float { op: FloatOp::Div },
    LaneOp::Float {
        op: FloatOp::Of { op: FloatUn::Sqrt },
    },
    LaneOp::Float {
        op: FloatOp::Of { op: FloatUn::Trunc },
    },
    LaneOp::FloatTest {
        cond: FloatCond::Eq,
    },
    LaneOp::FloatTest {
        cond: FloatCond::Ne,
    },
    LaneOp::FloatTest {
        cond: FloatCond::Lt,
    },
    LaneOp::FloatTest {
        cond: FloatCond::Le,
    },
    LaneOp::Vector {
        op: VectorOp::AndNot,
    },
    LaneOp::Vector { op: VectorOp::Shl },
    LaneOp::Vector { op: VectorOp::Shr },
    LaneOp::Vector { op: VectorOp::Sar },
    LaneOp::Vector {
        op: VectorOp::ZipLow,
    },
    LaneOp::Vector {
        op: VectorOp::ZipHigh,
    },
    LaneOp::Vector { op: VectorOp::Pack },
    LaneOp::Vector {
        op: VectorOp::PackSigned,
    },
    LaneOp::Vector {
        op: VectorOp::Narrow,
    },
    LaneOp::Vector {
        op: VectorOp::MulWide,
    },
    LaneOp::Vector {
        op: VectorOp::MulAdd,
    },
    LaneOp::Vector {
        op: VectorOp::SumAbs,
    },
    LaneOp::Vector { op: VectorOp::Tops },
    LaneOp::Vector {
        op: VectorOp::IntToFloat,
    },
    LaneOp::Vector {
        op: VectorOp::AddClamped,
    },
    LaneOp::Vector {
        op: VectorOp::SubClamped,
    },
    LaneOp::Vector {
        op: VectorOp::AddClampedSigned,
    },
    LaneOp::Vector {
        op: VectorOp::SubClampedSigned,
    },
    LaneOp::Vector {
        op: VectorOp::ExtendLow,
    },
    LaneOp::Vector {
        op: VectorOp::ExtendHigh,
    },
    LaneOp::Vector {
        op: VectorOp::MulHighSigned,
    },
    LaneOp::Vector {
        op: VectorOp::Magnitude,
    },
    LaneOp::Vector {
        op: VectorOp::FloatToInt,
    },
    LaneOp::Vector {
        op: VectorOp::WidenFloatLow,
    },
    LaneOp::Vector {
        op: VectorOp::WidenFloatHigh,
    },
    LaneOp::Vector {
        op: VectorOp::NarrowFloats,
    },
    LaneOp::Vector {
        op: VectorOp::IntToDoubleLow,
    },
    LaneOp::Vector {
        op: VectorOp::IntToDoubleHigh,
    },
    LaneOp::Vector {
        op: VectorOp::DoublesToInts,
    },
    LaneOp::Pick { low: 0, high: 0 },
    LaneOp::Choose { cond: Cond::Ult },
    LaneOp::Choose { cond: Cond::Ugt },
    LaneOp::Choose { cond: Cond::Slt },
    LaneOp::Choose { cond: Cond::Sgt },
    LaneOp::ShiftAnd {
        left: true,
        count: 0,
    },
    LaneOp::Lookup { high: false },
    LaneOp::Vector {
        op: VectorOp::ShlBy,
    },
    LaneOp::Vector {
        op: VectorOp::ShrBy,
    },
    LaneOp::Vector {
        op: VectorOp::SarBy,
    },
    LaneOp::Slide { skip: 1 },
    LaneOp::FloatChoose { greater: false },
    LaneOp::Vector {
        op: VectorOp::MulAddBytes,
    },
    LaneOp::Vector {
        op: VectorOp::MulLongLow,
    },
    LaneOp::Vector {
        op: VectorOp::MulLongHigh,
    },
    LaneOp::Vector {
        op: VectorOp::SpreadLow,
    },
    LaneOp::Vector {
        op: VectorOp::SpreadHigh,
    },
];

/// The operations that the processor has a way for.
pub fn lane_set<S: Joins>() -> LaneSet {
    let mut set = lanes::NONE;
    let candidates = CANDIDATES;
    let widths = WIDTHS;
    for i in 0..candidates.len() {
        for k in 0..widths.len() {
            if S::has_way(candidates[i], widths[k]) {
                lanes::add(&mut set, candidates[i], widths[k]);
            }
        }
    }
    set
}
