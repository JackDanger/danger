// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sends a statement on vectors the quick way or the slow one.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Locals use GoesOn, GoesOnTo, HoldsExisting };
ghost { from Rattle.flat.specs.Internal.Mir use Lists, ReadsValue };
ghost {
  from Rattle.flat.specs.Internal.Mir.Roads use
    AreOperands, FitsTask, IsDescribed, IsMadeAt, ReadsTask, listed, sources_in, vector_sources
};
ghost { from Rattle.flat.specs.Internal.Mir.Vectors use Looks };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.mir.specs.Meaning use operand_of, rvalue_of, vector_op_of };
ghost { use RattleLanguage.Syntax as Mir };

use crate::data::{Datum, WORD};
use crate::from_mir::{Reader, vectors};
use crate::lanes;
use crate::lanes::sides::{NO_SIDE, Side, Sides};
use crate::lanes::tasks::{Task, bytes_of, is_quick, task_of};
use crate::lanes::{Work, sides, slow};
use flat_ir::VECTOR_BYTES;
use mir::{Local, Mask, Operand, Rvalue, VectorOp};

/// One that has fewer than three repeats its last.
#[derive(Clone, Copy)]
pub struct Operands {
    a: Operand,
    b: Operand,
    c: Operand,
    count: u32,
}

const NO_OPERANDS: Operands = Operands {
    a: Operand::Copy(0),
    b: Operand::Copy(0),
    c: Operand::Copy(0),
    count: 0,
};

pub fn operation<level l>(r: &mut Reader<'_, '_>, local: Local, op: VectorOp<'_>) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    ensures meaning {
        ReadsValue r.old r.new local (Mir.vector local (vector_op_of op)) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let work = lanes::work_of(&op);
    if let Work::Moves = work {
        return vectors::operation(r, local, op, VECTOR_BYTES as u32);
    }
    let operands = operands_of(&op);
    let sides = sides_of(r, local, operands);
    let bytes = bytes_of(sides);
    if is_quick(work, sides, bytes) {
        return vectors::operation(r, local, op, bytes);
    }
    slowly(r, local, task_of(op), operands, sides)
}

fn slowly<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    task: Task<'_>,
    operands: Operands,
    sides: Sides,
) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old × SideExists r.old.l sides.made }
    requires sides {
        SideExists r.old.l sides.a × SideExists r.old.l sides.b × SideExists r.old.l sides.c
    }
    ensures meaning { ReadsTask r.old r.new local task operands sides result }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if let Task::Other = &task {
        return WORD.at(r.l.decline());
    }
    let ty = r.home(local).ty;
    list(r, operands);
    slow::on_arguments(&mut r.l, task, ty, sides)
}

fn list<level l>(r: &mut Reader<'_, '_>, operands: Operands)
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { Lists r.old r.new (listed operands) }
    ensures exists { GoesOn r.old r.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if operands.count == 0 {
        return;
    }
    vectors::give(r, operands.a);
    if operands.count == 1 {
        return;
    }
    vectors::give(r, operands.b);
    if operands.count == 2 {
        return;
    }
    vectors::give(r, operands.c);
}

fn operands_of(op: &VectorOp<'_>) -> Operands
    ensures { AreOperands result (vector_sources (vector_op_of op.now)) }
{
    match op {
        VectorOp::EachLane(value) => operands_in(value),
        VectorOp::AllOnesIf(test) => operands_in(test),
        VectorOp::Select(Mask::TopBits(a), b, c) => three(*a, *b, *c),
        VectorOp::Select(Mask::SetBits(a), b, c) => three(*a, *b, *c),
        VectorOp::SetLane(a, b, c) => three(*a, *b, *c),
        VectorOp::Shuffle(a, b, _) => two(*a, *b),
        VectorOp::Swizzle(_, a, b) => two(*a, *b),
        VectorOp::Fold(_, a, b) => two(*a, *b),
        VectorOp::GetLane(a, b) => two(*a, *b),
        VectorOp::ToBitmask(a) => one(*a),
        _ => NO_OPERANDS,
    }
}

fn operands_in(value: &Rvalue<'_>) -> Operands
    ensures { AreOperands result (sources_in (rvalue_of value.now)) }
{
    match value {
        Rvalue::Operand(a) => one(*a),
        Rvalue::ChooseBits(_, a) => one(*a),
        Rvalue::Unary(_, _, a) => one(*a),
        Rvalue::Binary(_, _, a, b) => two(*a, *b),
        Rvalue::MulAdd(_, _, a, b, c) => three(*a, *b, *c),
        Rvalue::Cast(_, _, a) => one(*a),
        Rvalue::RoundingCast(_, _, _, a) => one(*a),
        Rvalue::TruncatingCast(_, _, a) => one(*a),
        Rvalue::SaturatingCast(_, _, a) => one(*a),
        Rvalue::BitCast(_, _, a) => one(*a),
        _ => NO_OPERANDS,
    }
}

#[total]
fn one(a: Operand) -> Operands
    ensures { AreOperands result [ operand_of a ] }
{
    Operands {
        a,
        b: a,
        c: a,
        count: 1,
    }
}

#[total]
fn two(a: Operand, b: Operand) -> Operands
    ensures { AreOperands result [ operand_of a, operand_of b ] }
{
    Operands {
        a,
        b,
        c: b,
        count: 2,
    }
}

#[total]
fn three(a: Operand, b: Operand, c: Operand) -> Operands
    ensures { AreOperands result [ operand_of a, operand_of b, operand_of c ] }
{
    Operands { a, b, c, count: 3 }
}

fn sides_of<level l>(r: &mut Reader<'_, '_>, local: Local, operands: Operands) -> Sides
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    ensures meaning { Looks r.old r.new (FitsTask r.old local operands result) }
    ensures exists { GoesOn r.old r.new × SideExists r.new.l result.made }
    ensures sides {
        SideExists r.new.l result.a × SideExists r.new.l result.b × SideExists r.new.l result.c
    }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let made = made_side(r, local);
    if operands.count == 0 {
        return Sides {
            made,
            a: NO_SIDE,
            b: NO_SIDE,
            c: NO_SIDE,
        };
    }
    let a = side(r, operands.a);
    let b = side(r, operands.b);
    let c = side(r, operands.c);
    Sides { made, a, b, c }
}

fn made_side<level l>(r: &mut Reader<'_, '_>, local: Local) -> Side
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    ensures meaning { Looks r.old r.new (IsMadeAt r.old local result) }
    ensures exists { GoesOn r.old r.new × SideExists r.new.l result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let shape = r.layouts.shape(r.home(local).declared);
    sides::of_shape(&mut r.l, r.layouts, shape)
}

fn side<level l>(r: &mut Reader<'_, '_>, operand: Operand) -> Side
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { Looks r.old r.new (IsDescribed r.old (operand_of operand) result) }
    ensures exists { GoesOn r.old r.new × SideExists r.new.l result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let ty = match operand {
        Operand::Copy(local) if local < r.homes.len() => r.home(local).declared,
        Operand::Constant(ty, _) => ty,
        _ => {
            r.l.decline();
            return NO_SIDE;
        }
    };
    let shape = r.layouts.shape(ty);
    sides::of_shape(&mut r.l, r.layouts, shape)
}
