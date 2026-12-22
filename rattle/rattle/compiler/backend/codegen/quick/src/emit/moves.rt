// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that go with calls and variables, and moves that are made all at once.

ghost { from Rattle.flat.specs.Internal.Writing.Effects use CanBeMade, MakesAll, Writes };
ghost {
  from Rattle.flat.specs.Internal.Writing.Emitting use
    ComesBack, Operates, SameButCode, SameTables, SavesFor
};
ghost {
  from Rattle.flat.specs.Internal.Writing.Moving use
    AreBlocked, AreCycles, AreNeeded, AreSound, HasFree, IsStorable, Leaves, Nears, Receives,
    Spills, renamed, swapped
};
ghost { from Rattle.flat.specs.Internal.Writing.Ranges use CanWrite, HasSmallFrame, ReloadsExist };
ghost { from Rattle.flat.specs.Internal.Writing.Vectors use Reloads };
ghost { from Rattle.flat.specs.View use number_of, program_of };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { use Rattle.flat_machine.specs.Live };
ghost { from Rattle.flat_machine.specs.Live use returns_here };

use crate::allocate::is_last;
use crate::builder::Builder;
use crate::emit::frame::pushed;
use crate::emit::places::{assign, fetch, home, is_in, life, place, store};
use crate::emit::{Emitter, Place, vectors};
use crate::encode::floats::store_vector;
use crate::encode::{Encoder, memory, words};
use crate::sweep::NO_REGISTER;
use crate::table::Table;
use flat_ir::*;

#[inline(always)]
pub fn get<level l>(e: &mut Emitter<'_>, op: Op, position: u32)
where
    l >= 1,
    logic l
    requires { CanWrite e.old position op × (op.kind ≡ Kinds.Get) }
    ensures same { SameButCode e.old e.new }
    ensures operates { op.kind ≡ Kinds.Get → Operates e.old e.new position op }
{
    let to = home(e, position);
    let number = number(e.b, op.c);
    let (own, own_slot) = home(e, number + e.count);
    let from = if own == NO_REGISTER {
        Place::Slot(own_slot)
    } else {
        Place::Register(own)
    };
    if op.class == FLOAT {
        vectors::assign(e.out, to, from, own_slot);
    } else {
        assign(e.out, to, from, own_slot);
    }
}

#[inline(always)]
fn number(b: &Builder, variable: Variable) -> u32
    requires { variable < length b.now.variables }
    ensures { result ≡ number_of b.now variable }
{
    b.entry(variable).number
}

#[inline(always)]
pub fn set<level l>(e: &mut Emitter<'_>, op: Op, position: u32)
where
    l >= 1,
    logic l
    requires { CanWrite e.old position op × (op.kind ≡ Kinds.Set) }
    ensures same { SameButCode e.old e.new }
    ensures operates { op.kind ≡ Kinds.Set → Operates e.old e.new position op }
{
    let from = place(e, op.a);
    let (to, own) = (home(e, op.c), home(e, op.a).1);
    if e.b.op(op.a).class == FLOAT {
        vectors::assign(e.out, to, from, own);
    } else {
        assign(e.out, to, from, own);
    }
}

#[inline(always)]
pub fn incoming<level l>(e: &mut Emitter<'_>, op: Op, position: u32)
where
    l >= 1,
    logic l
    requires { CanWrite e.old position op × (op.kind ≡ Kinds.Incoming) × HasSmallFrame e.old }
    ensures same { SameButCode e.old e.new }
    ensures operates { op.kind ≡ Kinds.Incoming → Operates e.old e.new position op }
{
    let (register, slot) = home(e, position);
    let above = e.frame.size + 8 + pushed(e.a.used);
    let from = if op.x == ON_STACK {
        Place::Slot(above + op.d * 8)
    } else {
        Place::Register(op.x)
    };
    receive(e.out, slot, from);
    if register != NO_REGISTER && register != op.x {
        e.moves.push((register, from));
    }
}

/// A float is stored whole, since a whole load of half a store waits.
#[inline(always)]
fn receive<level l>(out: &mut Encoder, slot: u32, from: Place)
where
    l >= 1,
    logic l
    ensures { IsStorable 8 from → Writes out.old out.new (Receives slot from) }
{
    if let Place::Register(own) = from
        && own >= XMM0
        && slot != NONE
    {
        return store_vector(out, memory(RSP, slot), own);
    }
    spill(out, slot, from);
}

#[inline(always)]
fn spill<level l>(out: &mut Encoder, slot: u32, from: Place)
where
    l >= 1,
    logic l
    ensures { IsStorable 8 from → Writes out.old out.new (Spills slot from) }
{
    if slot != NONE {
        store(out, memory(RSP, slot), 8, from, RAX);
    }
}

#[inline(always)]
pub fn outgoing<level l>(e: &mut Emitter<'_>, op: Op, position: u32)
where
    l >= 1,
    logic l
    requires { CanWrite e.old position op × (op.kind ≡ Kinds.Outgoing) }
    ensures same { SameButCode e.old e.new }
    ensures operates { op.kind ≡ Kinds.Outgoing → Operates e.old e.new position op }
{
    let from = place(e, op.a);
    if op.a == ANY {
        return;
    } else if op.x == ON_STACK {
        return store(e.out, memory(RSP, op.d * 8), 8, from, RAX);
    }
    e.moves.push((op.x, from));
}

/// Stores the registers that the call overwrites, if their words aren't in the frame yet.
pub fn before_call<level l>(e: &mut Emitter<'_>, op: Op, call: u32)
where
    l >= 1,
    logic l
    requires { ReloadsExist e.old.s.now e.old.a.now }
    ensures same { SameButCode e.old e.new × (e.new.moves.old ≡ e.old.moves.old) }
    ensures saves { SavesFor e.old e.new op call }
{
    if !is_crossed(e.b, op, call) {
        return;
    }
    for index in e.oldest..e.a.reloaded.len() {
        let (own, start) = e.a.reloaded.item(index);
        let life = life(e, own);
        if start >= call {
            break;
        } else if call < life.end && life.register != NO_REGISTER && life.slot == NONE {
            spill(
                e.out,
                e.a.sources.item(index),
                Place::Register(life.register),
            );
        }
    }
}

/// Whether this is a call after which a run may go on.
#[inline(always)]
fn is_crossed(b: &Builder, op: Op, position: u32) -> bool
    ensures { result ≡ returns_here op && not (Live.is_last (program_of b.now) position) }
{
    op.kind == Kind::Call && op.x != FOR_GOOD && !is_last(b, position)
}

/// Puts the incoming words in their registers, and loads what the call overwrote.
pub fn after_call<level l>(e: &mut Emitter<'_>, call: u32)
where
    l >= 1,
    logic l
    requires { ReloadsExist e.old.s.now e.old.a.now × CanBeMade e.old.moves.old }
    ensures same { SameTables e.old e.new }
    ensures comes_back { ComesBack e.old e.new call }
{
    make_moves(e.out, e.moves);
    for index in e.oldest..e.a.reloaded.len() {
        let (own, start) = e.a.reloaded.item(index);
        let life = life(e, own);
        if start >= call || call == NONE {
            break;
        } else if life.end <= call && index == e.oldest {
            e.oldest = index + 1;
        } else if call < life.end && life.register != NO_REGISTER {
            reload(e.out, life.register, e.a.sources.item(index));
        }
    }
}

#[inline(always)]
fn reload<level l>(out: &mut Encoder, register: u8, slot: u32)
where
    l >= 1,
    logic l
    ensures { register < 32 → Writes out.old out.new (Reloads register slot) }
{
    if register >= XMM0 {
        vectors::fetch(out, register, Place::Slot(slot));
    } else {
        fetch(out, register, Place::Slot(slot));
    }
}

pub fn make_moves<level l>(out: &mut Encoder, moves: &mut Table<(u8, Place)>)
where
    l >= 1,
    logic l
    requires { CanBeMade moves.old }
    ensures { Writes out.old out.new (MakesAll moves.old) × (moves.new ≡ []) }
{
    for _round in 0..moves.len() * 2 {
        make_some(out, moves);
        if moves.is_empty() {
            return;
        }
    }
}

#[inline(always)]
fn make_some<level l>(out: &mut Encoder, moves: &mut Table<(u8, Place)>)
where
    l >= 1,
    logic l
    requires { (0 < length moves.old) × AreSound moves.old }
    ensures { Leaves out.old out.new moves.old moves.new × Nears moves.old moves.new }
{
    let (count, needed) = (moves.len(), sources(moves));
    make_free(out, moves, needed);
    if moves.len() == count {
        break_cycle(out, moves);
    }
}

#[inline(always)]
fn sources(moves: &Table<(u8, Place)>) -> u32
    ensures { AreNeeded result moves.now }
{
    let mut needed: u32 = 0;
    for index in 0..moves.len() {
        if let (to, Place::Register(from)) = moves.item(index)
            && from != to
        {
            needed |= bit(from as u32);
        }
    }
    needed
}

/// A move can be made once no other reads its register.
#[inline(always)]
fn make_free<level l>(out: &mut Encoder, moves: &mut Table<(u8, Place)>, needed: u32)
where
    l >= 1,
    logic l
    ensures {
        AreSound moves.old × AreNeeded needed moves.old
        → Leaves out.old out.new moves.old moves.new × AreBlocked needed moves.old moves.new
    }
{
    let mut kept = 0;
    for index in 0..moves.len() {
        let (to, from) = moves.item(index);
        if !has(needed, to as u32) || is_in(from, to) {
            fetch(out, to, from);
        } else {
            moves.put(kept, (to, from));
            kept += 1;
        }
    }
    moves.truncate(kept);
}

/// Only cycles are left, so each register has one reader.
fn break_cycle<level l>(out: &mut Encoder, moves: &mut Table<(u8, Place)>)
where
    l >= 1,
    logic l
    requires { (0 < length moves.old) × AreSound moves.old × AreCycles moves.old }
    ensures {
        Leaves out.old out.new moves.old moves.new
        × (length moves.new ≡ length moves.old)
        × HasFree moves.new
    }
{
    let (to, Place::Register(from)) = moves.item(0) else {
        unreachable!()
    };
    if to >= XMM0 {
        fetch(out, XMM15, Place::Register(to));
        rename(moves, to, XMM15);
    } else {
        words::exchange(out, to, from);
        rename(moves, to, from);
    }
}

fn rename(moves: &mut Table<(u8, Place)>, first: u8, second: u8)
    ensures { moves.new ≡ renamed first second moves.old }
{
    for index in 0..moves.len() {
        let (to, from) = moves.item(index);
        moves.put(index, (to, swap(from, first, second)));
    }
}

#[inline(always)]
#[total]
fn swap(place: Place, first: u8, second: u8) -> Place
    ensures { result ≡ swapped first second place }
{
    match place {
        Place::Register(own) if own == first => Place::Register(second),
        Place::Register(own) if own == second => Place::Register(first),
        _ => place,
    }
}
