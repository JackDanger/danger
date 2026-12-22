// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Accesses through a pointer that lives in a slot. `rax` keeps it from one to the next.

ghost { from Rattle.flat.specs.Internal.Writing.Effects use IsGiven, IsTarget, Suits, Writes };
ghost {
  from Rattle.flat.specs.Internal.Writing.Emitting use
    IsSlotOf, OperatesAlone, SameButCode, holding, holding_if
};
ghost {
  from Rattle.flat.specs.Internal.Writing.Holding use
    Brings, IsThrough, LoadsThrough, PointsThrough, StoresThrough
};
ghost { from Rattle.flat.specs.Internal.Writing.Ranges use CanWrite };
ghost { from Rattle.flat.types use emit-Place as Places };
ghost { from Rattle.flat_ir.specs.Program use Program };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::emit::places::{fetch, home, place};
use crate::emit::{Emitter, Place, keep, places, target};
use crate::encode::{Encoder, floats, memory, words};
use flat_ir::*;

#[inline(always)]
pub fn is_through(op: Op) -> bool
    ensures { IsTrue result → IsThrough op }
{
    matches!(op.kind, Kind::Load | Kind::Store | Kind::Address)
        && op.b == ANY
        && op.width != VECTOR_BYTES
}

/// The slot of the pointer, if it has no register.
#[inline(always)]
pub fn slot_of(e: &Emitter<'_>, op: Op, _position: u32) -> Option<u32>
    requires { CanWrite e.now _position op }
    ensures { IfSome result λ slot. IsSlotOf e.now op.a slot }
{
    match place(e, op.a) {
        Place::Slot(slot) => Some(slot),
        _ => None,
    }
}

/// Gives the value that `rax` has afterward, or `ANY`.
pub fn access<level l>(
    e: &mut Emitter<'_>,
    op: Op,
    position: u32,
    slot: u32,
    is_held: bool,
) -> Value
where
    l >= 1,
    logic l
    requires { CanWrite e.old position op × IsThrough op × IsSlotOf e.old op.a slot }
    ensures same { SameButCode e.old e.new }
    ensures operates {
        OperatesAlone e.old e.new position op (holding_if is_held op.a) (holding result 0xffffffff)
    }
{
    if op.kind == Kind::Store {
        return write(e, op, position, slot, is_held);
    }
    let home = home(e, position);
    let to = target(home.0, op.class);
    if op.kind == Kind::Load {
        load(e.out, op, slot, is_held, to);
    } else {
        point(e.out, op, slot, is_held, to);
    }
    keep(e.out, home, to);
    unless_overwritten(op.a, to)
}

#[inline(always)]
#[total]
fn unless_overwritten(value: Value, to: u8) -> Value
    ensures { result ≡ cond (eqb to 0) 0 value }
{
    if to == RAX { ANY } else { value }
}

#[inline(always)]
fn write<level l>(e: &mut Emitter<'_>, op: Op, position: u32, slot: u32, is_held: bool) -> Value
where
    l >= 1,
    logic l
    requires {
        CanWrite e.old position op
        × IsThrough op
        × IsSlotOf e.old op.a slot
        × (op.kind ≡ Kinds.Store)
    }
    ensures same { SameButCode e.old e.new }
    ensures operates {
        OperatesAlone e.old e.new position op (holding_if is_held op.a) (holding result 0xffffffff)
    }
{
    let value = place(e, op.c);
    store(e.out, op, slot, is_held, value);
    op.a
}

#[inline(always)]
fn bring<level l>(out: &mut Encoder, slot: u32, is_held: bool)
where
    l >= 1,
    logic l
    ensures { Writes out.old out.new (Brings is_held (Places.Slot slot)) }
{
    if !is_held {
        fetch(out, RAX, Place::Slot(slot));
    }
}

#[inline(always)]
fn load<level l>(out: &mut Encoder, op: Op, slot: u32, is_held: bool, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op (Places.Slot slot) (Places.Constant 0) × IsTarget program op to
        → IsThrough op × (op.kind ≡ Kinds.Load)
        → Writes out.old out.new (LoadsThrough program op is_held (Places.Slot slot) to)
    }
{
    bring(out, slot, is_held);
    let from = memory(RAX, op.d);
    if op.class == FLOAT {
        floats::load_float(out, op.width, to, from);
    } else {
        words::extend(out, to, from, op.width, op.c != 0);
    }
}

#[inline(always)]
fn point<level l>(out: &mut Encoder, op: Op, slot: u32, is_held: bool, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op (Places.Slot slot) (Places.Constant 0) × IsTarget program op to
        → IsThrough op × (op.kind ≡ Kinds.Address)
        → Writes out.old out.new (PointsThrough program op is_held (Places.Slot slot) to)
    }
{
    bring(out, slot, is_held);
    words::lea(out, 8, to, memory(RAX, op.d));
}

#[inline(always)]
fn store<level l>(out: &mut Encoder, op: Op, slot: u32, is_held: bool, value: Place)
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op (Places.Slot slot) (Places.Constant 0) × Suits program op.c value
        → IsThrough op × (op.kind ≡ Kinds.Store)
        → Writes out.old out.new (StoresThrough program op is_held (Places.Slot slot) value)
    }
{
    bring(out, slot, is_held);
    places::store(out, memory(RAX, op.d), op.width, value, R11);
}
