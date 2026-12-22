// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads the statements on vectors.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Locals use GoesOn, GoesOnTo, HoldsExisting };
ghost { from Rattle.flat.specs.Internal.Mir use Lists, ReadsValue };
ghost {
  from Rattle.flat.specs.Internal.Mir.Vectors use
    FitsWork, HasLanes, IsFullAt, ListsNext, Looks, Makes, ReadsWork, sources_of
};
ghost { from Rattle.flat.specs.Internal.Operating.Lanes use IsSize };
ghost { from Rattle.flat.specs.Internal.Types use HasWidth };
ghost { from Rattle.mir.specs.Meaning use operand_of, vector_op_of };
ghost { use RattleLanguage.Syntax as Mir };

use crate::calls::passing;
use crate::data::{Datum, Type, WORD};
use crate::from_mir::Reader;
use crate::lanes;
use crate::lanes::Work;
use crate::lanes::listed::on_arguments;
use crate::lanes::tasks::are_alike;
use mir::{Local, Mask, Operand, Rvalue, UnaryOp, VectorOp};

pub fn operation<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    op: VectorOp<'_>,
    bytes: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires given { (local < length r.old.homes) × IsSize bytes }
    requires exist { HoldsExisting r.old }
    ensures meaning {
        ReadsValue r.old r.new local (Mir.vector local (vector_op_of op)) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match op {
        VectorOp::FromArray(source) => r.operand(source),
        VectorOp::ToArray(source) => r.operand(source),
        VectorOp::Reinterpret(source) => r.operand(source),
        VectorOp::EachLane(Rvalue::Operand(a)) => work_on(r, local, Work::Fills, a, a, a, bytes),
        VectorOp::EachLane(Rvalue::Unary(UnaryOp::Not, _, a)) => {
            work_on(r, local, Work::Complements, a, a, a, bytes)
        }
        VectorOp::EachLane(Rvalue::Binary(operator, _, a, b)) => {
            work_on(r, local, Work::Computes(operator), a, b, b, bytes)
        }
        VectorOp::AllOnesIf(Rvalue::Binary(operator, _, a, b)) => {
            work_on(r, local, Work::Tests(operator), a, b, b, bytes)
        }
        VectorOp::ToBitmask(a) => work_on(r, local, Work::TakesSigns, a, a, a, bytes),
        VectorOp::Select(Mask::TopBits(mask), a, b) => {
            work_on(r, local, Work::Selects, mask, a, b, bytes)
        }
        _ => WORD.at(r.l.decline()),
    }
}

/// A work with fewer operands repeats its last.
fn work_on<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    work: Work,
    a: Operand,
    b: Operand,
    c: Operand,
    bytes: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires given { (local < length r.old.homes) × IsSize bytes }
    requires exist { HoldsExisting r.old }
    ensures meaning {
        ReadsWork r.old r.new local work (operand_of a) (operand_of b) (operand_of c) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (first, lane) = fit(r, local, work, a, b, c, bytes);
    list(r, work, a, b, c);
    on_arguments(&mut r.l, work, first, lane, bytes)
}

/// The types of the lanes of the first operand and of the others.
fn fit<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    work: Work,
    a: Operand,
    b: Operand,
    c: Operand,
    bytes: u32,
) -> (Type, Type)
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    ensures meaning {
        Looks r.old r.new (
          FitsWork r.old bytes local work
            (operand_of a)
            (operand_of b)
            (operand_of c)
            result.0 result.1)
    }
    ensures exists { HasWidth result.0 × HasWidth result.1 × GoesOn r.old r.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let first = lane_in(r, a, bytes);
    let lane = lane_in(r, b, bytes);
    let last = lane_in(r, c, bytes);
    r.l.is_supported &= last == lane;
    check_result(r, local, work, first, lane, bytes);
    (first, lane)
}

fn check_result<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    work: Work,
    first: Type,
    lane: Type,
    bytes: u32,
)
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    ensures meaning { Looks r.old r.new (Makes r.old bytes local work first lane) }
    ensures exists { GoesOn r.old r.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if let Work::TakesSigns = work {
        r.l.is_supported &= first == lane;
        return;
    }
    let made = lane_of(r, local, bytes);
    r.l.is_supported &= are_alike(work, first, lane, made);
}

fn lane_of<level l>(r: &mut Reader<'_, '_>, local: Local, bytes: u32) -> Type
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    ensures meaning { Looks r.old r.new (IsFullAt r.old bytes local result) }
    ensures exists { GoesOn r.old r.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let shape = r.layouts.shape(r.home(local).declared);
    lanes::lane_of(&mut r.l, r.layouts, shape, bytes)
}

fn lane_in<level l>(r: &mut Reader<'_, '_>, operand: Operand, bytes: u32) -> Type
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { Looks r.old r.new (HasLanes r.old bytes (operand_of operand) result) }
    ensures exists { HasWidth result × GoesOn r.old r.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let ty = match operand {
        Operand::Copy(local) if local < r.homes.len() => r.home(local).declared,
        Operand::Constant(ty, _) => ty,
        _ => {
            r.l.decline();
            return WORD;
        }
    };
    let shape = r.layouts.shape(ty);
    lanes::lane_in(&mut r.l, r.layouts, shape, bytes)
}

fn list<level l>(r: &mut Reader<'_, '_>, work: Work, a: Operand, b: Operand, c: Operand)
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        Lists r.old r.new (sources_of work (operand_of a) (operand_of b) (operand_of c))
    }
    ensures exists { GoesOn r.old r.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    give(r, a);
    match work {
        Work::Computes(_) => give(r, b),
        Work::Tests(_) => give(r, b),
        Work::Selects => {
            give(r, b);
            give(r, c);
        }
        _ => {}
    }
}

pub fn give<level l>(r: &mut Reader<'_, '_>, operand: Operand)
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ListsNext r.old r.new (operand_of operand) }
    ensures exists { GoesOn r.old r.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let value = r.operand(operand);
    r.l.arguments.push((value, passing(value.ty)));
}
