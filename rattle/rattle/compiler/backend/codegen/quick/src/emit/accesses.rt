// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Addresses, and the operations on memory.

ghost {
  from Rattle.flat.specs.Internal.Writing.Accessing use
    Addresses, CanPoint, CopiesFirst, HasAddress, IsAddress, IsRoomy, Points, Synchronizes, can_add,
    displaced
};
ghost {
  from Rattle.flat.specs.Internal.Writing.Effects use
    Computes, Copies, IsGiven, IsTarget, Loads, Stores, Suits, Writes
};
ghost { from Rattle.flat.specs.Internal.Writing.Vectors use LoadsWhole, StoresWhole };
ghost { from Rattle.flat_ir.specs.Program use Program };
ghost { from Rattle.flat_ir.types use Kind as Kinds, Op as Ops };

use crate::data::memory::LONGEST_UNROLLED;
use crate::emit::places::{fetch, in_register};
use crate::emit::{Place, places, vectors};
use crate::encode::{Encoder, Rm, floats, memory, words};
use flat_ir::*;
use limits::MAX_OFFSET;

/// So many bytes after where the pointer points.
#[inline(always)]
fn displaced<level l>(out: &mut Encoder, pointer: Place, scratch: u8, more: u32) -> Rm
where
    l >= 1,
    logic l
    ensures form { result ≡ displaced pointer scratch more }
    ensures points {
        (scratch < 16) × ((displaced pointer scratch more).base < 16) × CanPoint pointer
        → Writes out.old out.new (Points pointer scratch more)
    }
{
    match pointer {
        Place::Frame(offset) if can_add(offset, more) => memory(RSP, offset.wrapping_add(more)),
        _ => memory(in_register(out, pointer, scratch), more),
    }
}

/// Whether one displacement from `rsp` reaches `offset + more`, with room left for an unrolled
/// copy. `more` is signed, and a negative one always fits.
#[inline(always)]
fn can_add(offset: u32, more: u32) -> bool
    ensures { result ≡ can_add offset more }
{
    let end = offset as u64 + more as u64 + LONGEST_UNROLLED as u64;
    more > MAX_OFFSET || end <= MAX_OFFSET as u64
}

/// For a store, this leaves `r11` free.
#[inline(always)]
fn address<level l>(out: &mut Encoder, op: Op, base: Place, index: Place) -> Rm
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op base index × HasAddress op
        → IsAddress op result × Writes out.old out.new (Addresses program op base index result)
    }
{
    let rm = displaced(out, base, RAX, op.d);
    if op.b == ANY {
        return rm;
    }
    let rm = Rm {
        base: rm.base,
        index: in_register(out, index, if rm.base == RAX { R11 } else { RAX }),
        scale: op.x,
        offset: rm.offset,
    };
    if rm.index == R11 && op.kind == Kind::Store {
        words::lea(out, 8, RAX, rm);
        return memory(RAX, 0);
    }
    rm
}

#[inline(always)]
pub fn pointer<level l>(out: &mut Encoder, op: Op, base: Place, index: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op base index × IsTarget program op to × (op.kind ≡ Kinds.Address)
        → Writes out.old out.new (Computes program op base index to to)
    }
{
    let from = address(out, op, base, index);
    words::lea(out, 8, to, from);
}

#[inline(always)]
pub fn load<level l>(out: &mut Encoder, op: Op, base: Place, index: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op base index × IsTarget program op to × (op.kind ≡ Kinds.Load)
        → ¬ (op.width ≡ 16)
        → Writes out.old out.new (Loads program op base index to)
    }
{
    let from = address(out, op, base, index);
    if op.class == FLOAT {
        floats::load_float(out, op.width, to, from);
    } else {
        words::extend(out, to, from, op.width, op.c != 0);
    }
}

#[inline(always)]
pub fn store<level l>(out: &mut Encoder, op: Op, base: Place, index: Place, value: Place)
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op base index × Suits program op.c value × (op.kind ≡ Kinds.Store)
        → ¬ (op.width ≡ 16)
        → Writes out.old out.new (Stores program op base index value)
    }
{
    let to = address(out, op, base, index);
    places::store(out, to, op.width, value, R11);
}

pub fn load_vector<level l>(out: &mut Encoder, op: Op, base: Place, index: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op base index × IsTarget program op to × (op.kind ≡ Kinds.Load)
        → op.width ≡ 16
        → Writes out.old out.new (LoadsWhole program op base index to)
    }
{
    let from = address(out, op, base, index);
    floats::load_vector(out, to, from);
}

pub fn store_vector<level l>(out: &mut Encoder, op: Op, base: Place, index: Place, value: Place)
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op base index × Suits program op.c value × (op.kind ≡ Kinds.Store)
        → op.width ≡ 16
        → Writes out.old out.new (StoresWhole program op base index value)
    }
{
    let to = address(out, op, base, index);
    let from = vectors::hold(out, value, XMM15);
    floats::store_vector(out, to, from);
}

pub fn copy<level l>(out: &mut Encoder, size: u32, to: Place, from: Place)
where
    l >= 1,
    logic l
    requires { (16 ≤ size) × (size ≤ 256) }
    ensures {
        (program : Program) (op : Ops)
        → IsGiven program op to from × (op.kind ≡ Kinds.Copy) × (op.d ≡ size)
        → Writes out.old out.new (Copies program op to from)
    }
{
    let to = displaced(out, to, RAX, 0);
    let from = displaced(out, from, R11, 0);
    copy_bytes(out, size, to, from);
}

/// A last word goes by itself. A load that two stores cover has to wait for both.
#[inline(always)]
fn copy_bytes<level l>(out: &mut Encoder, size: u32, to: Rm, from: Rm)
where
    l >= 1,
    logic l
    requires { (16 ≤ size) × (size ≤ 256) }
    ensures {
        (16 ≤ size) × (size ≤ 256) × IsRoomy to × IsRoomy from
        → Writes out.old out.new (CopiesFirst to from size size)
    }
{
    if size % 16 != 8 {
        return copy_first(out, size, size, to, from);
    }
    let done = size - 8;
    copy_first(out, size, done, to, from);
    let source = memory(from.base, from.offset.wrapping_add(done));
    floats::load_float(out, 8, XMM15, source);
    let target = memory(to.base, to.offset.wrapping_add(done));
    floats::store_float(out, 8, target, XMM15);
}

#[inline(always)]
fn copy_first<level l>(out: &mut Encoder, _size: u32, first: u32, to: Rm, from: Rm)
where
    l >= 1,
    logic l
    requires { (16 ≤ first) × (first ≤ _size) × (_size ≤ 256) }
    ensures { IsRoomy to × IsRoomy from → Writes out.old out.new (CopiesFirst to from _size first) }
{
    for count in 0..first.div_ceil(16) {
        let done = (count * 16).min(first - 16);
        floats::load_vector(
            out,
            XMM15,
            memory(from.base, from.offset.wrapping_add(done)),
        );
        floats::store_vector(out, memory(to.base, to.offset.wrapping_add(done)), XMM15);
    }
}

/// Gives the register with the result, of which only the low bytes mean anything.
pub fn atomic<level l>(out: &mut Encoder, op: Op, pointer: Place, operand: Place, new: Place) -> u8
where
    l >= 1,
    logic l
    ensures register { result ≡ 0 }
    ensures syncs {
        (program : Program)
        → IsGiven program op pointer operand × Suits program op.c new × (op.kind ≡ Kinds.Atomic)
        → Synchronizes op pointer operand new out.old out.new
    }
{
    let word = displaced(out, pointer, R11, 0);
    fetch(out, RAX, operand);

    match op.x {
        ATOMIC_STORE => words::store(out, op.width, word, RAX),
        ATOMIC_LOAD | SWAP | FETCH_ADD => words::sync(out, op.x, op.width, word, RAX),
        _ => {
            // This needs a third register, which waits in an `xmm` one.
            let third = if word.base == RCX { RDX } else { RCX };
            floats::to_xmm(out, 8, XMM15, third);
            fetch(out, third, new);
            words::sync(out, COMPARE_SWAP, op.width, word, third);
            floats::from_xmm(out, 8, third, XMM15);
        }
    }
    RAX
}
