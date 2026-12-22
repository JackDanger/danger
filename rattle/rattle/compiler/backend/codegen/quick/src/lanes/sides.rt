// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operands of an operation that goes one lane at a time.

ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use IsBacked, ScalarExists, StaysListed, StaysListedWith
};
ghost {
  from Rattle.flat.specs.Internal.Operating.Sides use
    Chooses, FindsScalarSide, FindsSide, Indexes, SideExists, Spills, TableExists, TakesLane,
    TestsFlag, TestsSign, as_lane
};
ghost { from Rattle.flat.specs.Internal.Types use HasWidth };
ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from Rattle.limits.specs.TheConstants use MAX_SLOW_LANES };
ghost { from RattleLemmas.Options use IfSome };

use crate::data::doubles::NO_DOUBLES;
use crate::data::{Datum, EMPTY, Form, Lowerer, Type, WORD, memory, parts, vectors};
use crate::fold::arithmetic::{alu, multiply};
use crate::fold::{address, bytes};
use crate::{fold, scalars};
use flat_ir::*;
use layout::{Layouts, ShapeId};
use limits::MAX_SLOW_LANES;
use mir::Ty;

/// A vector, or a scalar that stands for itself in each lane. That has no count.
#[derive(Clone, Copy)]
pub struct Side {
    pub value: Datum,
    pub lane: Type,
    pub count: u32,
    /// Whether the lanes are integers of a fixed size.
    pub is_plain: bool,
}

/// Of the result and of the operands, before they have values.
#[derive(Clone, Copy)]
pub struct Sides {
    pub made: Side,
    pub a: Side,
    pub b: Side,
    pub c: Side,
}

/// In place of an operand that isn't there.
pub const NO_SIDE: Side = Side {
    value: Datum {
        ty: EMPTY,
        at: NONE,
    },
    lane: WORD,
    count: 0,
    is_plain: true,
};

pub fn of_scalar(l: &mut Lowerer, ty: Ty, count: u32) -> Side
    requires { IsBacked l.old × (count ≤ MAX_SLOW_LANES) }
    ensures meaning { FindsScalarSide l.old l.new ty count result }
    ensures exists { StaysListed l.old l.new × SideExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !matches!(ty, Ty::Int(_) | Ty::Float(_) | Ty::MaybeNan(_)) {
        l.decline();
        return NO_SIDE;
    }
    let lane = l.scalar_type(ty);
    if !lane.is_scalar() {
        l.decline();
        return NO_SIDE;
    }
    Side {
        lane,
        count,
        is_plain: matches!(ty, Ty::Int(_)),
        ..NO_SIDE
    }
}

pub fn of_shape<level l>(l: &mut Lowerer, layouts: &Layouts<'_>, shape: Option<ShapeId>) -> Side
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IfSome shape (IsCurrent layouts.now) }
    ensures meaning { FindsSide layouts.now l.old l.new shape result }
    ensures exists { StaysListed l.old l.new × SideExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(shape) = shape {
        if let layout::Kind::Scalar(ty) = layouts.kind(shape) {
            return of_scalar(l, ty, 0);
        } else if let layout::Kind::Simd(count) = layouts.kind(shape)
            && 0 < count
            && count <= MAX_SLOW_LANES
            && let Some(element) = layouts.element(shape)
            && let layout::Kind::Scalar(ty) = layouts.kind(element)
        {
            return of_scalar(l, ty, count as u32);
        }
    }
    l.decline();
    NO_SIDE
}

/// The lane's bytes, as a scalar of this form.
pub fn lane<level l>(l: &mut Lowerer, side: Side, index: u32, form: Form) -> Datum
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old × SideExists l.old side × HasWidth (as_lane side form) × (index ≤ MAX_SLOW_LANES)
    }
    ensures meaning { TakesLane l.old l.new side index form result }
    ensures exists { StaysListed l.old l.new × ScalarExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let ty = Type {
        form,
        size: side.lane.size,
    };
    if side.count > 0 {
        let found = parts::part(l, side.value, index * ty.size, ty, NO_DOUBLES);
        return l.scalar(found);
    } else if side.value.ty != side.lane {
        return WORD.at(l.decline());
    } else if side.lane == ty {
        return side.value;
    }
    let word = bytes::to_word(&mut l.b, side.value.at, ty.width());
    ty.at(scalars::from_word(l, ty, word))
}

pub fn own_lane<level l>(l: &mut Lowerer, side: Side, index: u32) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old side × (index ≤ MAX_SLOW_LANES) }
    ensures meaning { TakesLane l.old l.new side index side.lane.form result }
    ensures exists { StaysListed l.old l.new × ScalarExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    lane(l, side, index, side.lane.form)
}

/// One if the lane's top bit is set, or else zero.
pub fn sign<level l>(l: &mut Lowerer, side: Side, index: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old side × (index ≤ MAX_SLOW_LANES) }
    ensures meaning { TestsSign l.old l.new side index result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let bits = lane(l, side, index, Form::Unsigned);
    let top = fold::constant(&mut l.b, top_bit(side.lane.width()));
    bytes::compare(&mut l.b, ABOVE_OR_EQUAL, 8, bits.at, top)
}

/// One if the lane has the bit that its index names, or else zero.
pub fn flag<level l>(l: &mut Lowerer, side: Side, index: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old side × (index < MAX_SLOW_LANES) }
    ensures meaning { TestsFlag l.old l.new side index result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let bits = lane(l, side, index, Form::Unsigned);
    let own = fold::constant(&mut l.b, only_bit(index));
    let kept = alu(&mut l.b, AND, 8, bits.at, own);
    bytes::compare(&mut l.b, EQUAL, 8, kept, own)
}

#[inline(always)]
#[total]
pub(super) fn only_bit(index: u32) -> u64
    requires { index < MAX_SLOW_LANES }
    ensures { result ≡ 2 ^ index }
{
    1 << index
}

#[inline(always)]
#[total]
fn top_bit(width: u8) -> u64
    requires { (0 < width) × (width ≤ 8) }
    ensures { result ≡ 2 ^ (8 * width - 1) }
{
    1 << (8 * width - 1)
}

/// The first if the test is one, and the second if it is zero. They are integers of one type.
pub fn pick<level l>(l: &mut Lowerer, test: Value, on_true: Datum, on_false: Datum) -> Datum
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b test
        × ScalarExists l.old on_true
        × ScalarExists l.old on_false
    }
    ensures meaning { Chooses l.old l.new test on_true on_false result }
    ensures exists { StaysListed l.old l.new × ScalarExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    l.is_supported &= on_true.ty == on_false.ty;
    if let Some(known) = fold::bits(&l.b, test) {
        return if known == 0 { on_false } else { on_true };
    }
    let difference = alu(&mut l.b, SUB, 8, on_true.at, on_false.at);
    let change = multiply(&mut l.b, 8, difference, test);
    on_false.ty.at(alu(&mut l.b, ADD, 8, on_false.at, change))
}

/// The same vector, where an index can reach it.
pub fn in_memory<level l>(l: &mut Lowerer, side: Side) -> Side
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old side }
    ensures meaning { Spills l.old l.new side result }
    ensures same { result ≡ record side { value = result.value } }
    ensures exists { StaysListed l.old l.new × TableExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if side.value.ty.form == Form::Memory {
        return side;
    }
    let size = side.value.ty.size;
    let room = l.room(size);
    let to = address::address(&l.b, room);
    vectors::store(l, to, side.value);
    let form = Form::Memory;
    Side {
        value: Type { form, size }.at(room),
        ..side
    }
}

/// The bytes of the lane that the word names.
pub fn element<level l>(l: &mut Lowerer, table: Side, index: Value, form: Form) -> Datum
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × TableExists l.old table
        × ValueExists l.old.b index
        × HasWidth (as_lane table form)
    }
    ensures meaning { Indexes l.old l.new table index form result }
    ensures exists { StaysListed l.old l.new × ScalarExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if table.value.ty.form != Form::Memory || table.value.at == NONE {
        return WORD.at(l.decline());
    }
    let ty = Type {
        form,
        size: table.lane.size,
    };
    let start = address::address(&l.b, table.value.at);
    let from = address::index(&mut l.b, start, index, ty.size as u64);
    memory::load(l, ty, from, NO_DOUBLES)
}
