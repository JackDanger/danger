// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines on words that are known.

ghost {
  from Rattle.simplify.specs.Walk.Told.Counts use
    EachLane, EqualLanes, FoldsTo, NoNans, Products, Zips
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::Line;
use crate::walk::state::Stage;
use crate::walk::tables::values::Values;
use machine::Width;
use mid::{BinOp, Cond, FloatCond, LaneOp, VectorOp};
use support::word;

/// The sum of two words, or their difference.
fn combined(sum: bool, x: u64, y: u64) -> u64
    ensures { result ≡ cond sum ((x + y) % 2 ^ 64) ((x + 2 ^ 64 - y) % 2 ^ 64) }
{
    if sum {
        word::add(x, y)
    } else {
        word::sub(x, y)
    }
}

/// The sum in each lane, or the difference, with no carry from lane to lane.
fn each_lane(w: Width, sum: bool, a: u64, b: u64) -> u64
    ensures { EachLane w sum a b result }
{
    let bits = word::bits(w);
    let mut out: u64 = 0;
    for i in 0..8 / word::bytes(w) {
        let whole = combined(sum, a >> (i * bits), b >> (i * bits));
        out |= word::low(w, whole) << (i * bits);
    }
    out
}

fn products(w: Width, a: u64, b: u64) -> u64
    ensures { Products w a b result }
{
    let bits = word::bits(w);
    let mut out: u64 = 0;
    for i in 0..8 / word::bytes(w) {
        let first = word::low(w, a >> (i * bits));
        let second = word::low(w, b >> (i * bits));
        let whole = word::mul(first, second);
        out |= word::low(w, whole) << (i * bits);
    }
    out
}

/// All ones in each lane where the words are equal.
fn equal_lanes(w: Width, a: u64, b: u64) -> u64
    ensures { EqualLanes w a b result }
{
    let bits = word::bits(w);
    let mut out: u64 = 0;
    for i in 0..8 / word::bytes(w) {
        let same = word::low(w, a >> (i * bits)) == word::low(w, b >> (i * bits));
        let lane = if same { word::mask(w) } else { 0 };
        out |= lane << (i * bits);
    }
    out
}

/// Whether no lane is an infinity or a NaN.
fn are_finite(w: Width, word: u64) -> bool
    ensures { T result → NoNans w word }
{
    match w {
        Width::W32 => word >> 23 & 0xFF != 0xFF && word >> 55 & 0xFF != 0xFF,
        Width::W64 => word >> 52 & 0x7FF != 0x7FF,
        _ => false,
    }
}

/// Whether the line turns a mask of no lane or of all lanes into its opposite.
fn flips_mask(a: u64, b: u64) -> bool {
    b == u64::MAX && (a == 0 || a == u64::MAX)
}

/// Whether an `Xor` of two known words folds. Before the last walk only a flip of a whole mask
/// does, since `extremes` and `clamped` look for the others.
fn folds_flip(stage: Stage, a: u64, b: u64) -> bool {
    stage == Stage::Last || flips_mask(a, b)
}

/// A half of each word, side by side.
fn zipped(op: VectorOp, a: u64, b: u64) -> Option<u64>
    ensures { Zips op a b result }
{
    match op {
        VectorOp::ZipLow => Some(a % HALF + b % HALF * HALF),
        VectorOp::ZipHigh => Some(a / HALF + b / HALF * HALF),
        _ => None,
    }
}

const HALF: u64 = 1 << 32;

pub fn known(v: &Values, line: Line, stage: Stage) -> Option<u64>
    requires { InTable line.lhs × InTable line.rhs }
    ensures { FoldsTo v.now line result }
{
    let a = v.known_of(line.lhs);
    let b = v.known_of(line.rhs);
    if !a.is_exact() || !b.is_exact() {
        return None;
    }
    match line.op {
        LaneOp::Each { op: BinOp::Add } => Some(each_lane(line.w, true, a.lo, b.lo)),
        LaneOp::Each { op: BinOp::Sub } => Some(each_lane(line.w, false, a.lo, b.lo)),
        LaneOp::FloatTest {
            cond: FloatCond::Ne,
        } if a.lo == b.lo && are_finite(line.w, a.lo) => { Some(0) }
        LaneOp::FloatTest {
            cond: FloatCond::Eq,
        } if a.lo == b.lo && are_finite(line.w, a.lo) => { Some(u64::MAX) }
        LaneOp::Test { cond: Cond::Eq } => Some(equal_lanes(line.w, a.lo, b.lo)),
        LaneOp::Each { op: BinOp::Xor } if folds_flip(stage, a.lo, b.lo) => Some(a.lo ^ b.lo),
        LaneOp::Each { op: BinOp::And } => Some(a.lo & b.lo),
        LaneOp::Each { op: BinOp::Or } => Some(a.lo | b.lo),
        LaneOp::Each { op: BinOp::Mul } => Some(products(line.w, a.lo, b.lo)),
        LaneOp::Vector { op } if line.w == Width::W32 => zipped(op, a.lo, b.lo),
        _ => None,
    }
}
