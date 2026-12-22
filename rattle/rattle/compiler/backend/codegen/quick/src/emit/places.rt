// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where values are, and the moves of one value.

ghost { from Rattle.flat.specs.Internal.Writing.Effects use CanMove, Fetches, Writes, operand_for };
ghost {
  from Rattle.flat.specs.Internal.Writing.Emitting use
    IsGiven, IsPlaceOf, IsReadAt, home_of, setup_of
};
ghost { from Rattle.flat.specs.Internal.Writing.Forms use IsSize, IsSmall, IsWidth };
ghost {
  from Rattle.flat.specs.Internal.Writing.Moving use
    Assigns, CanStore, FetchesLow, Holds, IsStorable, Offers, StoresTo, holder, offered
};
ghost { from Rattle.flat.specs.Internal.Writing.Ranges use CanPlace, HasHome };
ghost { from Rattle.flat.specs.Swept use life_at };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat.types use emit-Place as Places };
ghost { from Rattle.flat_ir.specs.Program use op_at };
ghost { from RattleLemmas.Options use IfSome, IsNone };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::emit::{Emitter, Place};
use crate::encode::{Encoder, Rm, direct, floats, memory, words};
use crate::sweep::{Life, NO_REGISTER};
use flat_ir::*;

/// The functions that are too large to inline take this, so that no call copies the operation.
#[inline(always)]
pub fn lend(b: &Builder, position: u32) -> &Op
    requires { position < length b.now.ops }
    ensures { result.now ≡ op_at (program_of b.now) position }
{
    &b.ops.as_slice()[position as usize]
}

#[inline(always)]
pub fn life(e: &Emitter<'_>, index: u32) -> Life
    requires { index < length e.now.s.now.lives }
    ensures { result ≡ life_at e.now.b.now e.now.s.now index }
{
    e.s.lives.item(index)
}

#[inline(always)]
pub fn home(e: &Emitter<'_>, index: u32) -> (u8, u32)
    requires { HasHome e.now.s.now index }
    ensures { result ≡ home_of e.now.b.now e.now.s.now index }
{
    let mut own = life(e, index);
    if own.shared != 0 {
        own = life(e, own.shared);
    }
    (own.register, own.slot)
}

#[inline(always)]
pub fn place(e: &Emitter<'_>, value: Value) -> Place
    requires { CanPlace e.now value }
    ensures {
        (given : IsGiven e.now) (position : ℕ)
        → IsReadAt (setup_of given) position value
        → IsPlaceOf (setup_of given) value result
    }
{
    let op = e.b.op(value);
    if op.kind == Kind::Constant {
        return Place::Constant(op.c as u64 + 0x1_0000_0000 * op.d as u64);
    } else if op.kind == Kind::Frame {
        return Place::Frame(e.a.offsets.item(op.c).wrapping_add(op.d));
    }
    let (register, slot) = home(e, value);
    if register == NO_REGISTER {
        Place::Slot(slot)
    } else {
        Place::Register(register)
    }
}

#[inline(always)]
#[total]
pub fn is_in(place: Place, register: u8) -> bool
    ensures { IsTrue result ↔ (place ≡ Places.Register register) }
{
    matches!(place, Place::Register(own) if own == register)
}

/// A constant that an instruction of this width can hold.
#[inline(always)]
#[total]
pub fn small(place: Place, width: u8) -> Option<u64>
    ensures is_small {
        IfSome result λ word.
          IsSmall word
          × (own : ℕ) × (place ≡ Places.Constant own)
          × (word % 256 ^ min width 8 ≡ own % 256 ^ min width 8)
    }
    ensures is_large {
        (own : ℕ) → place ≡ Places.Constant own → IsWidth width → IsNone result → width ≡ 8
    }
{
    let Place::Constant(word) = place else {
        return None;
    };
    let word = extended(word, width, true);
    if fits(word, 32) { Some(word) } else { None }
}

/// This may change the flags.
pub fn fetch<level l>(out: &mut Encoder, to: u8, from: Place)
where
    l >= 1,
    logic l
    ensures { CanMove to from → Writes out.old out.new (Fetches to from) }
{
    match from {
        Place::Register(own) if own == to => {}
        Place::Register(own) if to >= XMM0 => floats::move_float(out, to, own),
        Place::Slot(slot) if to >= XMM0 => floats::load_float(out, 8, to, memory(RSP, slot)),
        // `ANY` is the one constant that a float can be.
        _ if to >= XMM0 => {}

        Place::Register(own) => words::mov(out, 8, to, direct(own)),
        Place::Slot(slot) => words::mov(out, 8, to, memory(RSP, slot)),
        Place::Frame(offset) => words::lea(out, 8, to, memory(RSP, offset)),
        Place::Constant(0) => words::alu(out, XOR, 4, to, direct(to)),
        Place::Constant(word) => words::constant(out, to, word),
    }
}

#[inline(always)]
pub fn fetch_as<level l>(out: &mut Encoder, to: u8, from: Place, width: u8)
where
    l >= 1,
    logic l
    ensures { CanMove to from × IsSize width → Writes out.old out.new (FetchesLow to from width) }
{
    match from {
        Place::Register(own) if own == to => {}
        Place::Register(own) if own < XMM0 => words::mov(out, width, to, direct(own)),
        _ => fetch(out, to, from),
    }
}

#[inline(always)]
pub fn in_register<level l>(out: &mut Encoder, from: Place, scratch: u8) -> u8
where
    l >= 1,
    logic l
    ensures register { result ≡ holder from scratch }
    ensures holds { scratch < 32 → Writes out.old out.new (Holds from scratch) }
{
    if let Place::Register(own) = from {
        return own;
    }
    fetch(out, scratch, from);
    scratch
}

#[inline(always)]
pub fn source<level l>(out: &mut Encoder, from: Place, scratch: u8) -> Rm
where
    l >= 1,
    logic l
    ensures operand { result ≡ operand_for (offered from scratch) }
    ensures offers { scratch < 32 → Writes out.old out.new (Offers from scratch) }
{
    match from {
        Place::Slot(slot) => memory(RSP, slot),
        _ => direct(in_register(out, from, scratch)),
    }
}

pub fn store<level l>(out: &mut Encoder, to: Rm, width: u8, from: Place, scratch: u8)
where
    l >= 1,
    logic l
    ensures {
        CanStore to width from scratch → Writes out.old out.new (StoresTo to width from scratch)
    }
{
    if let Place::Constant(word) = from
        && width != 2
        && (width < 8 || fits(word, 32))
    {
        return words::store_constant(out, width, to, word);
    }
    let register = in_register(out, from, scratch);
    if register >= XMM0 {
        floats::store_float(out, width, to, register);
    } else {
        words::store(out, width, to, register);
    }
}

/// `own` is the slot that already has the value.
pub fn assign<level l>(out: &mut Encoder, home: (u8, u32), from: Place, own: u32)
where
    l >= 1,
    logic l
    ensures {
        ((home.0 ≡ 255) × IsStorable 8 from) ⊎ (CanMove home.0 from × ¬ (home.0 ≡ 4))
        → Writes out.old out.new (Assigns home.0 home.1 from own)
    }
{
    let (register, slot) = home;
    if register != NO_REGISTER {
        fetch(out, register, from);
    }
    if slot != NONE && slot != own {
        store(
            out,
            memory(RSP, slot),
            8,
            if register == NO_REGISTER {
                from
            } else {
                Place::Register(register)
            },
            RAX,
        );
    }
}
