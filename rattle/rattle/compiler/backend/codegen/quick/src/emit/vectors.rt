// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations on vectors, and the moves of all that an `xmm` register holds.

ghost {
  from Rattle.flat.specs.Internal.Writing.Effects use Computes, IsGiven, IsTarget, Suits, Writes
};
ghost { from Rattle.flat.specs.Internal.Writing.Forms use IsSize, IsWidth, IsXmm };
ghost { from Rattle.flat.specs.Internal.Writing.Moving use holder };
ghost {
  from Rattle.flat.specs.Internal.Writing.Vectors use
    AssignsWhole, Brings, ComputesWhole, ComputesWholeWith, FetchesWhole, HoldsWhole, IsFloatPlace,
    IsStrandPlace, brought
};
ghost { from Rattle.flat.types use emit-Place as Places };
ghost { from Rattle.flat_ir.specs.Operators use lane_of };
ghost { from Rattle.flat_ir.specs.Program use Program, has_lanes, takes_constant };
ghost { from Rattle.flat_ir.types use Kind as Kinds, Op as Ops };
ghost { from Rattle.flat_machine.specs.Internal.Spelling use IsCarried };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::emit::Place;
use crate::emit::places::{in_register, is_in, source};
use crate::encode::{Encoder, direct, floats, memory, vectors, words};
use crate::sweep::NO_REGISTER;
use flat_ir::*;

pub fn fetch<level l>(out: &mut Encoder, to: u8, from: Place)
where
    l >= 1,
    logic l
    ensures { IsXmm to × IsFloatPlace from → Writes out.old out.new (FetchesWhole to from) }
{
    match from {
        Place::Register(own) if own != to => floats::move_float(out, to, own),
        Place::Slot(slot) => floats::load_vector(out, to, memory(RSP, slot)),
        _ => {}
    }
}

#[inline(always)]
pub fn hold<level l>(out: &mut Encoder, from: Place, scratch: u8) -> u8
where
    l >= 1,
    logic l
    ensures register { result ≡ holder from scratch }
    ensures holds { IsXmm scratch → Writes out.old out.new (HoldsWhole from scratch) }
{
    if let Place::Register(own) = from {
        return own;
    }
    fetch(out, scratch, from);
    scratch
}

/// `own` is the slot that already has the value.
pub fn assign<level l>(out: &mut Encoder, home: (u8, u32), from: Place, own: u32)
where
    l >= 1,
    logic l
    ensures {
        ((home.0 ≡ 255) ⊎ IsXmm home.0) × IsFloatPlace from
        → Writes out.old out.new (AssignsWhole home.0 home.1 from own)
    }
{
    let (register, slot) = home;
    if register != NO_REGISTER {
        fetch(out, register, from);
    }
    if slot != NONE && slot != own {
        let holder = if register == NO_REGISTER {
            hold(out, from, XMM15)
        } else {
            register
        };
        floats::store_vector(out, memory(RSP, slot), holder);
    }
}

/// Gives the register with the result.
pub fn lanes<level l>(out: &mut Encoder, op: Op, left: Place, right: Place, to: u8) -> u8
where
    l >= 1,
    logic l
    requires { IsTrue (has_lanes op.x op.width) }
    ensures {
        (program : Program)
        → IsGiven program op left right × IsTarget program op to × (op.kind ≡ Kinds.Lanes)
        → Writes out.old out.new (ComputesWhole program op left right to result)
    }
{
    let to = if !is_in(right, to) || is_in(left, to) {
        to
    } else {
        XMM15
    };
    fetch(out, to, left);
    let from = hold(out, right, XMM14);
    vectors::lanes(out, op.x, op.width, to, from);
    to
}

/// Gives the register with the result.
pub fn mul_add<level l>(
    out: &mut Encoder,
    op: Op,
    left: Place,
    right: Place,
    addend: Place,
    to: u8,
) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op left right
          × Suits program op.c addend
          × IsTarget program op to
          × ((op.kind ≡ Kinds.FloatMulAdd) × ¬ (op.x ≡ 0))
        → Writes out.old out.new (ComputesWholeWith program op left right addend to result)
    }
{
    let is_read = is_in(left, to) | is_in(right, to);
    let to = if is_read { XMM15 } else { to };
    fetch(out, to, addend);
    let second = source(out, right, XMM14);
    let first = hold(out, left, XMM14);
    floats::add_products(out, op.width, to, first, second);
    to
}

pub fn broadcast<level l>(out: &mut Encoder, width: u8, value: Place, to: u8)
where
    l >= 1,
    logic l
    requires { IsWidth width }
    ensures {
        (program : Program) (op : Ops) (other : Places)
        → IsGiven program op value other
          × IsTarget program op to
          × (op.kind ≡ Kinds.Broadcast)
          × (op.width ≡ width)
        → Writes out.old out.new (ComputesWhole program op value other to to)
    }
{
    if let Place::Constant(0) = value {
        return vectors::lanes(out, LANE_XOR, width, to, to);
    }
    if let Place::Constant(bits) = value
        && is_carried(width, bits)
    {
        return vectors::spread(out, width, to, bits);
    }
    let from = in_register(out, value, RAX);
    floats::to_xmm(out, if width == 8 { 8 } else { 4 }, to, from);
    vectors::lanes(out, LANE_SPREAD, width, to, to);
}

/// Whether the instruction that sets it ends with just these bytes.
#[total]
fn is_carried(width: u8, bits: u64) -> bool
    ensures { IsTrue result → IsSize width × IsCarried (lane_of width) bits }
{
    if width == 4 {
        bits >> 32 == 0
    } else {
        width == 8 && bits >> 32 != 0 && bits < 0xFFFF_FFFF_8000_0000
    }
}

pub fn by_constant<level l>(out: &mut Encoder, op: Op, value: Place, to: u8)
where
    l >= 1,
    logic l
    requires { IsTrue (takes_constant op) }
    ensures {
        (program : Program) (other : Places)
        → IsGiven program op value other × IsTarget program op to × (op.kind ≡ Kinds.LanesBy)
        → Writes out.old out.new (ComputesWhole program op value other to to)
    }
{
    let from = hold(out, value, XMM15);
    if op.x == SHUFFLE {
        vectors::shuffle(out, to, from, byte(op.d));
    } else {
        vectors::shift(out, op.x, op.width, to, from, byte(op.d));
    }
}

pub fn get_half<level l>(out: &mut Encoder, op: Op, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (other : Places)
        → IsGiven program op value other × IsTarget program op to × (op.kind ≡ Kinds.GetLane)
        → Writes out.old out.new (Computes program op value other to to)
    }
{
    let mut from = hold(out, value, XMM15);
    if op.x != 0 {
        vectors::shuffle(out, XMM15, from, 0xEE);
        from = XMM15;
    }
    floats::from_xmm(out, 8, to, from);
}

/// Gives the register with the result.
pub fn set_half<level l>(out: &mut Encoder, op: Op, whole: Place, half: Place, to: u8) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op whole half × IsTarget program op to × (op.kind ≡ Kinds.SetLane)
        → Writes out.old out.new (ComputesWhole program op whole half to result)
    }
{
    if op.width == WOVEN {
        return weave(out, op, whole, half, to);
    }
    let word = in_register(out, half, RAX);
    if op.x != 0 {
        fetch(out, to, whole);
        floats::to_xmm(out, 8, XMM14, word);
        vectors::lanes(out, LANE_UNPACK_LOW, 8, to, XMM14);
        return to;
    } else if op.a == ANY {
        floats::to_xmm(out, 8, to, word);
        return to;
    }
    let rest = hold(out, whole, XMM15);
    floats::to_xmm(out, 8, XMM14, word);
    vectors::lanes(out, LANE_UNPACK_LOW, 8, XMM14, XMM14);
    vectors::lanes(out, LANE_UNPACK_HIGH, 8, XMM14, rest);
    XMM14
}

fn weave<level l>(out: &mut Encoder, op: Op, first: Place, second: Place, to: u8) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op first second
          × IsTarget program op to
          × ((op.kind ≡ Kinds.SetLane) × (op.width ≡ 16))
        → Writes out.old out.new (ComputesWhole program op first second to result)
    }
{
    let x = bring(out, first, op.x / FIRST_IS_WORD % 2 == 1, XMM15);
    if op.x % 4 == WEAVE_FOURS {
        vectors::shuffle(out, to, x, byte(op.d));
        return to;
    }
    let y = bring(out, second, op.x / SECOND_IS_WORD == 1, XMM14);
    let result = if y == to && x != to { XMM15 } else { to };
    fetch(out, result, Place::Register(x));
    let size = if matches!(op.d, 1 | 2 | 4) {
        byte(op.d)
    } else {
        8
    };
    vectors::lanes(out, LANE_UNPACK_LOW + op.x % 2, size, result, y);
    result
}

/// Gives the vector register that has it.
fn bring<level l>(out: &mut Encoder, from: Place, is_word: bool, scratch: u8) -> u8
where
    l >= 1,
    logic l
    ensures register { result ≡ brought from is_word scratch }
    ensures brings {
        IsXmm scratch × IsStrandPlace is_word from
        → Writes out.old out.new (Brings from is_word scratch)
    }
{
    if !is_word {
        return hold(out, from, scratch);
    }
    let word = in_register(out, from, RAX);
    floats::to_xmm(out, 8, scratch, word);
    scratch
}

pub fn signs<level l>(out: &mut Encoder, op: Op, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (other : Places)
        → IsGiven program op value other × IsTarget program op to × (op.kind ≡ Kinds.Signs)
        → Writes out.old out.new (Computes program op value other to to)
    }
{
    let from = hold(out, value, XMM15);
    vectors::signs(out, op.width, to, from);
    if op.x != 0 {
        words::immediate(out, XOR, 4, direct(to), 0xFFFF);
    }
}
