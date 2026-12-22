// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a statement on vectors asks for, and which way it goes.

ghost { from Rattle.flat.specs.Internal.Operating.Lanes use AreAlike, IsSize };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use HasTask, IsRecipe, operand_count };
ghost { from Rattle.mir.specs.Meaning use rvalue_of, vector_op_of };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::Type;
use crate::lanes::Work;
use crate::lanes::sides::{Side, Sides};
use flat_ir::VECTOR_BYTES;
use mir::{BinaryOp, List, Mask, Mode, Rvalue, UnaryOp, VectorOp};

/// A scalar, from the lanes of the operands.
#[derive(Clone, Copy)]
pub enum Recipe {
    Copies,
    Unary(UnaryOp),
    Binary(BinaryOp),
    Converts,
    Truncates,
    Saturates,
    Reinterprets,
}

/// What each lane of the result is.
#[derive(Clone, Copy)]
pub enum Each {
    Computes(Recipe),
    Tests(Recipe),
    Selects,
    /// By the bits of an integer, of which the lowest is for the first lane.
    Follows,
    Sets,
    Counts,
    /// The product of the first two and the sum with the third, rounded once.
    Fuses,
}

#[derive(Drop)]
pub enum Task<'a> {
    Builds(Each),
    Shuffles(List<'a, u32>),
    Swizzles(Option<u32>),
    Folds(BinaryOp),
    Gets,
    TakesSigns,
    Other,
}

impl<'a> Task<'a> {
    pub fn operand_count(&self) -> u32
        ensures { result ≡ operand_count self.now }
    {
        match self {
            Task::Builds(Each::Computes(Recipe::Binary(_))) => 2,
            Task::Builds(Each::Tests(Recipe::Binary(_))) => 2,
            Task::Builds(Each::Selects) => 3,
            Task::Builds(Each::Follows) => 3,
            Task::Builds(Each::Sets) => 3,
            Task::Builds(Each::Fuses) => 3,
            Task::Builds(Each::Counts) => 0,
            Task::Builds(_) => 1,
            Task::TakesSigns => 1,
            _ => 2,
        }
    }
}

pub fn task_of(op: VectorOp<'_>) -> Task<'_>
    ensures { HasTask (vector_op_of op) result }
{
    match op {
        VectorOp::EachLane(value) => in_each_lane(value),
        VectorOp::AllOnesIf(test) => match recipe_of(test) {
            Some(recipe) => Task::Builds(Each::Tests(recipe)),
            None => Task::Other,
        },
        VectorOp::LaneIndices => Task::Builds(Each::Counts),
        VectorOp::Select(Mask::TopBits(_), _, _) => Task::Builds(Each::Selects),
        VectorOp::Select(Mask::SetBits(_), _, _) => Task::Builds(Each::Follows),
        VectorOp::SetLane(..) => Task::Builds(Each::Sets),
        VectorOp::Shuffle(_, _, indices) => Task::Shuffles(indices),
        VectorOp::Swizzle(block, _, _) => Task::Swizzles(block),
        VectorOp::Fold(operator, _, _) => Task::Folds(operator),
        VectorOp::GetLane(..) => Task::Gets,
        VectorOp::ToBitmask(_) => Task::TakesSigns,
        _ => Task::Other,
    }
}

fn in_each_lane(value: Rvalue<'_>) -> Task<'_>
    ensures { HasTask (Mir.each_lane (rvalue_of value)) result }
{
    if let Rvalue::MulAdd(..) = value {
        return Task::Builds(Each::Fuses);
    }
    match recipe_of(value) {
        Some(recipe) => Task::Builds(Each::Computes(recipe)),
        None => Task::Other,
    }
}

fn recipe_of(value: Rvalue<'_>) -> Option<Recipe>
    ensures {
        IfSome result λ recipe. (sources : _) × IsRecipe (rvalue_of value) recipe sources
    }
{
    match value {
        Rvalue::Operand(_) => Some(Recipe::Copies),
        Rvalue::ChooseBits(..) => Some(Recipe::Copies),
        Rvalue::Unary(operator, _, _) => Some(Recipe::Unary(operator)),
        Rvalue::Binary(operator, _, _, _) => Some(Recipe::Binary(operator)),
        Rvalue::Cast(..) => Some(Recipe::Converts),
        Rvalue::RoundingCast(..) => Some(Recipe::Converts),
        Rvalue::TruncatingCast(..) => Some(Recipe::Truncates),
        Rvalue::SaturatingCast(..) => Some(Recipe::Saturates),
        Rvalue::BitCast(..) => Some(Recipe::Reinterprets),
        _ => None,
    }
}

/// Whether the processor can do it on all lanes at once. A missing operand repeats the last.
pub fn is_quick(work: Work, sides: Sides, bytes: u32) -> bool {
    let (made, a, b, c) = (sides.made, sides.a, sides.b, sides.c);
    let width = b.lane.size;
    let are_full = fills(a, bytes) && fills(b, bytes) && fills(c, bytes);
    let are_whole = are_full && b.lane == c.lane && a.lane.size == width;
    let is_made = made.count > 0 && fills(made, bytes) && made.lane.size == width;
    let are_same = a.lane == b.lane && made.lane == b.lane;
    are_whole
        && match work {
            Work::Fills | Work::Complements => is_made && are_same,
            Work::Computes(operator) => is_made && are_same && computes(operator, b.lane),
            Work::Tests(_) => is_made && a.lane == b.lane,
            Work::TakesSigns => true,
            Work::Selects => is_made && made.lane == b.lane,
            _ => false,
        }
}

/// Whether the lanes of the first operand, the others and the result suit the work.
#[total]
pub fn are_alike(work: Work, first: Type, lane: Type, made: Type) -> bool
    ensures { IsTrue result → AreAlike work first lane made }
{
    match work {
        Work::Tests(_) => first == lane && made.size == lane.size,
        Work::Selects => first.size == lane.size && made == lane,
        _ => first == lane && made == lane,
    }
}

/// How large the vectors are, if they go the quick way: one register, or two.
pub fn bytes_of(sides: Sides) -> u32
    ensures { IsSize result }
{
    let one = VECTOR_BYTES as u32;
    let counted = if sides.made.count > 0 {
        sides.made
    } else {
        sides.a
    };
    if counted.count.wrapping_mul(counted.lane.size) == 2 * one {
        2 * one
    } else {
        one
    }
}

fn fills(side: Side, bytes: u32) -> bool {
    let size = side.count.wrapping_mul(side.lane.size);
    side.is_plain && (side.count == 0 || size == bytes)
}

pub fn computes(operator: BinaryOp, lane: Type) -> bool {
    let width = lane.size;
    match operator {
        BinaryOp::Add(Mode::Wrapping) | BinaryOp::Sub(Mode::Wrapping) => true,
        BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => true,
        BinaryOp::Shl(Mode::Strict | Mode::Wrapping) => true,
        BinaryOp::Shr(Mode::Strict | Mode::Wrapping) => width < 8 || !lane.is_signed(),
        BinaryOp::Mul(Mode::Wrapping) => true,
        BinaryOp::Add(Mode::Saturating) | BinaryOp::Sub(Mode::Saturating) => width <= 2,
        BinaryOp::Min(Mode::Strict) | BinaryOp::Max(Mode::Strict) => true,
        _ => false,
    }
}
