// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One lane at a time, by the operators on scalars.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use Cond, Operand as Word, Test-Type as Test };
ghost { use Rattle.o3_tracking.specs.Operations as Words };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Has, IsSet as IsSet_, IsSound, Knows, Makes, greatest, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Inputs use lane_inputs };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives, floats_of };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Cooking use
    HasPart, HasParts, HasRecipe, HasSideFor, HasVector, MakesPart
};
ghost { use Rattle.to_mid.specs.Internal.Words.Scalars };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Vectors use
    Casts, CooksLanes, HasLanes, IsRecipeFor, IsShortKind, MakesLanes, ShowAll, Shows, ShowsRecipe,
    YieldsWord, by_bit, can_cook, cooked, in_each, ones_unless_zero, picked, top_bits, width_in
};
ghost { from Rattle.to_mid.types use vector-Side as Side };
ghost { from RattleLemmas.Options use IfSome };

use super::{Lanes, Side, part, side, width_of};
use crate::assign::{as_number, cast_to_int, scalar_binary, scalar_unary, to_float};
use crate::builder::{Builder, Word, is_true, number, test};
use crate::function::Lowering;
use crate::operator::float;
use crate::scalar::{Scalar, bytes_in, low_bytes};
use crate::value::{self, Part, Value};
use ids::Class;
use machine::{Float, Width};
use mid::{BinOp, Cond};
use mir::{BinaryOp, Mode, Operand, Rvalue, Ty, UnaryOp};

/// What each lane of a result is.
#[derive(Clone, Copy)]
pub(super) enum Recipe {
    Same(Side),
    Unary(UnaryOp, Scalar, Side),
    Binary(BinaryOp, Scalar, Side, Side),
    Cast(Mode, Scalar, Scalar, Side),
    MulAdd(Float, Side, Side, Side),
}

pub(super) fn recipe(pass: &Lowering<'_>, rvalue: Rvalue<'_>, count: u32) -> Option<Recipe>
    requires {
        IsSet_ pass.now × (target : ℕ) × Knows pass.now (greatest named_by (lane_inputs target rvalue))
    }
    ensures value { IfSome result (IsRecipeFor pass.now count rvalue) }
    ensures exists { IfSome result (HasRecipe pass.now.out count) }
{
    match rvalue {
        Rvalue::Operand(source) | Rvalue::BitCast(_, _, source) | Rvalue::ChooseBits(_, source) =>
            Some(Recipe::Same(side(pass, source, count)?)),
        Rvalue::Unary(op, ty, source) => {
            let kind = short(pass, ty)?;
            if !covers_unary(kind, op) {
                return None;
            }
            Some(Recipe::Unary(op, kind, side(pass, source, count)?))
        }
        Rvalue::Binary(op, ty, left, right) => {
            let kind = short(pass, ty)?;
            if !covers_binary(kind, op) {
                return None;
            }
            Some(Recipe::Binary(
                op,
                kind,
                side(pass, left, count)?,
                side(pass, right, count)?,
            ))
        }
        Rvalue::Cast(from, to, source) | Rvalue::RoundingCast(_, from, to, source) => cast(
            pass,
            Mode::Strict,
            from,
            to,
            source,
            count,
        ),
        Rvalue::TruncatingCast(from, to, source) => cast(
            pass,
            Mode::Wrapping,
            from,
            to,
            source,
            count,
        ),
        Rvalue::SaturatingCast(from, to, source) => cast(
            pass,
            Mode::Saturating,
            from,
            to,
            source,
            count,
        ),
        Rvalue::MulAdd(_, ty, first, second, third) => {
            let Scalar::Float(format) = short(pass, ty)? else {
                return None;
            };
            Some(Recipe::MulAdd(
                format,
                side(pass, first, count)?,
                side(pass, second, count)?,
                side(pass, third, count)?,
            ))
        }
        _ => None,
    }
}

fn covers_unary(kind: Scalar, op: UnaryOp) -> bool
    ensures { result ≡ Scalars.covers_unary kind op }
{
    let is_for_floats = matches!(
        op,
        UnaryOp::IsNan | UnaryOp::Canonical | UnaryOp::Sqrt(_) | UnaryOp::ToWhole(..)
    );
    match kind {
        Scalar::Int(_) => !is_for_floats,
        Scalar::Float(_) => is_for_floats || matches!(op, UnaryOp::Neg | UnaryOp::Abs(_)),
        Scalar::Bool | Scalar::Long(_) => true,
    }
}

pub(super) fn covers_binary(kind: Scalar, op: BinaryOp) -> bool
    ensures { result ≡ Scalars.covers_binary kind op }
{
    match kind {
        Scalar::Float(_) => matches!(
            op,
            BinaryOp::Add(_)
                | BinaryOp::Sub(_)
                | BinaryOp::Mul(_)
                | BinaryOp::Div(_)
                | BinaryOp::Min(_)
                | BinaryOp::Max(_)
                | BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
        ),
        _ => !matches!(
            op,
            BinaryOp::CarrylessMul
                | BinaryOp::CopySign
                | BinaryOp::Minimum(_)
                | BinaryOp::Maximum(_)
        ),
    }
}

fn cast(
    pass: &Lowering<'_>,
    mode: Mode,
    from: Ty,
    to: Ty,
    source: Operand,
    count: u32,
) -> Option<Recipe>
    requires { IsSet_ pass.now × Knows pass.now (named_by source) }
    ensures value { IfSome result (Casts pass.now count mode from to source) }
    ensures exists { IfSome result (HasRecipe pass.now.out count) }
{
    let target = short(pass, to)?;
    if let Scalar::Bool = target {
        return None;
    }
    Some(Recipe::Cast(mode, short(pass, from)?, target, side(pass, source, count)?))
}

fn short(pass: &Lowering<'_>, ty: Ty) -> Option<Scalar>
    ensures { IfSome result (IsShortKind pass.now ty) }
{
    let scalar = pass.scalar(ty)?;
    width_of(scalar)?;
    Some(scalar)
}

pub(super) fn lane(out: &mut Builder, value: Value, lanes: Lanes, index: u32) -> Word
    requires { HasVector out.old value lanes × (index < lanes.count) }
    ensures value {
        YieldsWord out.old out.new result
          (λ world regs. HasLanes world regs value lanes.count (Words.bytes_in lanes.width))
          λ _ bits. bits index
    }
    ensures exists { Makes out.old out.new result }
{
    let size = bytes_in(lanes.width);
    value::read(out, value.slice(index * size, size), lanes.kind.class())
}

fn lane_of(out: &mut Builder, side: Side, index: u32, count: u32) -> Word
    requires { HasSideFor out.old count side × (index < count) }
    ensures value {
        YieldsWord out.old out.new result (λ world regs. Shows world regs side) λ _ bits. bits index
    }
    ensures exists { Makes out.old out.new result }
{
    match side {
        Side::Lanes(value, lanes) => lane(out, value, lanes, index),
        Side::Scalar(word, _) => word,
    }
}

fn in_lane(out: &mut Builder, recipe: Recipe, index: u32, count: u32) -> Word
    requires { HasRecipe out.old count recipe × (index < count) }
    ensures value {
        YieldsWord out.old out.new result
          (λ world regs it.
            ShowsRecipe world regs recipe it
            × (in_each (can_cook (floats_of world) recipe) it index ≡ true))
          λ world it. in_each (cooked (floats_of world) recipe) it index
    }
    ensures exists { Makes out.old out.new result }
{
    match recipe {
        Recipe::Same(source) => lane_of(out, source, index, count),
        Recipe::Unary(op, scalar, source) => {
            let value = lane_of(out, source, index, count);
            scalar_unary(out, op, scalar, value)
        }
        Recipe::Binary(op, scalar, left, right) => {
            let first = lane_of(out, left, index, count);
            let second = lane_of(out, right, index, count);
            scalar_binary(out, op, scalar, first, second)
        }
        Recipe::Cast(mode, from, to, source) => {
            let value = lane_of(out, source, index, count);
            match to {
                Scalar::Int(int) => cast_to_int(out, mode, from, int, value),
                Scalar::Float(format) => to_float(out, as_number(from), format, value),
                _ => unreachable!(),
            }
        }
        Recipe::MulAdd(format, first, second, third) => {
            let a = lane_of(out, first, index, count);
            let b = lane_of(out, second, index, count);
            let c = lane_of(out, third, index, count);
            float::mul_add(out, format, a, b, c)
        }
    }
}

pub(super) fn lane_part(out: &mut Builder, made: Lanes, index: u32, bits: Word) -> Part
    requires { Has out.old bits × IsSound out.old × (made.count ≤ 64) × (index < made.count) }
    ensures value {
        let size = Words.bytes_in made.width in
        MakesPart out.old out.new (index * size) size bits result
    }
    ensures exists { HasPart out.old out.new result }
{
    let size = bytes_in(made.width);
    part(out, Class::Int, index * size, size, bits)
}

/// A test's result fills its lane.
fn widened(out: &mut Builder, own: Word, width: Width, is_test: bool) -> Word
    requires { Has out.old own }
    ensures value {
        Gives out.old out.new result λ regs.
          cond is_test (ones_unless_zero width (operand regs own)) (operand regs own)
    }
    ensures exists { Makes out.old out.new result }
{
    if !is_test {
        return own;
    }
    let ones = number(low_bytes(bytes_in(width)));
    out.select(Class::Int, is_true(own), ones, number(0))
}

pub(super) fn each_lane(out: &mut Builder, recipe: Recipe, made: Lanes, is_test: bool) -> Vec<Part>
    requires { HasRecipe out.old made.count recipe × IsSound out.old × (made.count ≤ 64) }
    ensures value { CooksLanes out.old out.new made result recipe is_test }
    ensures exists { HasParts out.old out.new result }
{
    let mut parts = Vec::new();
    for index in 0..made.count {
        let own = in_lane(out, recipe, index, made.count);
        let bits = widened(out, own, made.width, is_test);
        parts.push(lane_part(out, made, index, bits));
    }
    parts
}

pub(super) fn select(
    out: &mut Builder,
    mask: Side,
    on_true: Side,
    on_false: Side,
    made: Lanes,
) -> Vec<Part>
    requires {
        HasSideFor out.old made.count mask
        × HasSideFor out.old made.count on_true
        × HasSideFor out.old made.count on_false
        × IsSound out.old
        × (made.count ≤ 64)
    }
    ensures value {
        MakesLanes out.old out.new made result
          (λ world regs. ShowAll world regs mask on_true on_false)
          λ _. in_each (picked (width_in mask))
    }
    ensures exists { HasParts out.old out.new result }
{
    let mut parts = Vec::new();
    for index in 0..made.count {
        let flag = lane_of(out, mask, index, made.count);
        let first = lane_of(out, on_true, index, made.count);
        let second = lane_of(out, on_false, index, made.count);
        let is_set = test(Cond::Slt, mask.width(), flag, number(0));
        let bits = out.select(made.kind.class(), is_set, first, second);
        parts.push(lane_part(out, made, index, bits));
    }
    parts
}

pub(super) fn select_by_bits(
    out: &mut Builder,
    flags: Word,
    on_true: Side,
    on_false: Side,
    made: Lanes,
) -> Vec<Part>
    requires {
        Has out.old flags
        × HasSideFor out.old made.count on_true
        × HasSideFor out.old made.count on_false
        × IsSound out.old
        × (made.count ≤ 64)
    }
    ensures value {
        (w : _)
        → MakesLanes out.old out.new made result
            (λ world regs. ShowAll world regs (Side.Scalar flags w) on_true on_false)
            λ _. by_bit
    }
    ensures exists { HasParts out.old out.new result }
{
    let mut parts = Vec::new();
    for index in 0..made.count {
        let rest = out.whole(BinOp::Shr, flags, number(index as u64));
        let flag = out.whole(BinOp::And, rest, number(1));
        let first = lane_of(out, on_true, index, made.count);
        let second = lane_of(out, on_false, index, made.count);
        let is_set = test(Cond::Eq, Width::W64, flag, number(1));
        let bits = out.select(made.kind.class(), is_set, first, second);
        parts.push(lane_part(out, made, index, bits));
    }
    parts
}

pub(super) fn bitmask(out: &mut Builder, value: Value, lanes: Lanes) -> Word
    requires { HasVector out.old value lanes }
    ensures value {
        YieldsWord out.old out.new result
          (λ world regs. HasLanes world regs value lanes.count (Words.bytes_in lanes.width))
          λ _. top_bits lanes.width lanes.count
    }
    ensures exists { Makes out.old out.new result }
{
    let mut bits = number(0);
    for index in 0..lanes.count {
        let own = lane(out, value, lanes, index);
        let flag = out.flag(test(Cond::Slt, lanes.width, own, number(0)));
        let placed = out.whole(BinOp::Shl, flag, number(index as u64));
        bits = out.whole(BinOp::Add, bits, placed);
    }
    bits
}

pub(super) fn is_index(index: Word, wanted: u32) -> mid::Test
    ensures { result ≡ Test.Int Cond.Eq Width.W64 index (Word.Imm wanted) }
{
    test(Cond::Eq, Width::W64, index, number(wanted as u64))
}
