// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Addresses, loads and stores.

ghost {
  from Rattle.flat.specs.Adding use
    Appends, Computes, Finds, Has, access, always, known_value, moved, reached
};
ghost {
  from Rattle.flat.specs.Internal.Existing use
    AddressExists, GivesExisting, IsIndexed, StaysIndexed, ValueExists
};
ghost {
  from Rattle.flat.specs.Internal.Fine use
    AreFine, IsAddress, IsSide, IsStorable, IsWide, IsWidth, Makes, Refines
};
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Parts use IsSource, Stores };
ghost { from Rattle.flat_ir.specs.Operators use widened };
ghost { from Rattle.flat_ir.specs.Program use object_size };
ghost { from Rattle.flat_ir.specs.Words use plain };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::fold;
use crate::fold::{Address, arithmetic, bytes, is_near, widened};
use flat_ir::*;

#[inline(always)]
pub fn address(b: &Builder, pointer: Value) -> Address
    requires { IsIndexed b.now × ValueExists b.now pointer }
    ensures meaning {
        Has b.now pointer
        → Finds b.now b.now (reached result) (known_value pointer)
          × Has b.now result.base
          × Has b.now result.index
    }
    ensures fine { AreFine b.now → IsSide b.now false pointer → IsAddress b.now result }
    ensures exists { AddressExists b.now result }
{
    let op = b.at(pointer);
    if op.kind == Kind::Address {
        Address {
            base: op.a,
            index: op.b,
            scale: op.x,
            offset: op.d,
        }
    } else {
        Address {
            base: pointer,
            index: ANY,
            scale: 0,
            offset: 0,
        }
    }
}

pub fn pointer(b: &mut Builder, address: Address) -> Value
    requires { IsIndexed b.old × AddressExists b.old address }
    ensures meaning {
        Has b.old address.base
        → Has b.old address.index
        → Computes b.old b.new result (reached address)
    }
    ensures fine { AreFine b.old → IsAddress b.old address → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if address.index == ANY {
        let base = b.at(address.base);
        if address.offset == 0 {
            return address.base;
        } else if base.kind == Kind::Frame && stays_inside(b, base, address.offset) {
            return b.push(Op {
                x: 0,
                d: base.d.wrapping_add(address.offset),
                ..base
            });
        } else if let Some(bits) = fold::bits(b, address.base) {
            return fold::constant(b, bits.wrapping_add(widened(address.offset)));
        }
    }
    b.push(address.op(Kind::Address, 8, 8, 0))
}

/// Whether the address this much further is in the same object, or at its end.
#[inline(always)]
fn stays_inside(b: &Builder, frame: Op, offset: u32) -> bool
    requires { frame.c < length b.now.objects }
    ensures meaning {
        IsTrue result
        → widened ((frame.d + offset) % 2 ^ 32) ≡ (widened frame.d + widened offset) % 2 ^ 64
    }
    ensures inside {
        IsTrue result → (frame.d + offset) % 2 ^ 32 ≤ object_size b.now.objects frame.c
    }
{
    is_near(frame.d, widened(offset))
        && frame.d.wrapping_add(offset) <= b.objects.item(frame.c).size
}

#[inline(always)]
pub fn advance(b: &mut Builder, address: Address, bytes: u64) -> Address
    requires { IsIndexed b.old × AddressExists b.old address }
    ensures meaning {
        Has b.old address.base
        → Has b.old address.index
        → Finds b.old b.new (reached result) (moved (reached address) (always (plain bytes)) 1)
          × Has b.new result.base
          × Has b.new result.index
    }
    ensures fine {
        AreFine b.old → IsAddress b.old address → Refines b.old b.new × IsAddress b.new result
    }
    ensures exists { StaysIndexed b.old b.new × AddressExists b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if is_near(address.offset, bytes) {
        return address.plus(low(bytes));
    }
    let bytes = fold::constant(b, bytes);
    Address {
        base: b.push(op(Kind::Alu, 8, ADD, 8, address.base, bytes)),
        ..address
    }
}

pub fn index(b: &mut Builder, address: Address, index: Value, stride: u64) -> Address
    requires { IsIndexed b.old × AddressExists b.old address × ValueExists b.old index }
    ensures meaning {
        Has b.old address.base
        → Has b.old address.index
        → Has b.old index
        → Finds b.old b.new (reached result) (moved (reached address) (known_value index) stride)
          × Has b.new result.base
          × Has b.new result.index
    }
    ensures fine {
        AreFine b.old
        → IsAddress b.old address × IsSide b.old false index
        → Refines b.old b.new × IsAddress b.new result
    }
    ensures exists { StaysIndexed b.old b.new × AddressExists b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if let Some(count) = fold::bits(b, index) {
        return advance(b, address, count.wrapping_mul(stride));
    } else if stride == 0 {
        return address;
    }

    let base = without_index(b, address);
    let scale = byte(stride.trailing_zeros().min(3));
    let factor = fold::constant(b, shifted_down(stride, scale));
    Address {
        index: arithmetic::multiply(b, 8, index, factor),
        base,
        scale,
        ..address
    }
}

#[inline(always)]
fn without_index(b: &mut Builder, address: Address) -> Value
    requires { IsIndexed b.old × AddressExists b.old address }
    ensures meaning {
        Has b.old address.base
        → Computes b.old b.new result (reached (record address { offset = 0 }))
    }
    ensures fine { AreFine b.old → IsAddress b.old address → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if address.index == ANY {
        return address.base;
    }
    b.push(Address {
        offset: 0,
        ..address
    }
    .op(Kind::Address, 8, 8, 0))
}

#[inline(always)]
pub fn load(b: &mut Builder, from: Address, width: u8, is_signed: bool) -> Value
    requires { IsIndexed b.old × AddressExists b.old from }
    ensures meaning {
        Appends b.old b.new
          (access from Kind.Load width (cond is_signed 8 width) (cond is_signed 1 0))
          result
    }
    ensures fine {
        AreFine b.old → IsAddress b.old from × IsWidth width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(from.op(
        Kind::Load,
        width,
        if is_signed { 8 } else { width },
        is_signed as u32,
    ))
}

pub fn load_float(b: &mut Builder, from: Address, width: u8) -> Value
    requires { IsIndexed b.old × AddressExists b.old from }
    ensures meaning { Appends b.old b.new (access from Kind.Load width 16 0) result }
    ensures fine {
        AreFine b.old → IsAddress b.old from × IsWide width → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(from.op(Kind::Load, width, FLOAT, 0))
}

pub fn store(b: &mut Builder, to: Address, width: u8, value: Value)
    requires { IsIndexed b.old × AddressExists b.old to × ValueExists b.old value }
    ensures meaning { Has b.old value → Stores b.old b.new to width value }
    ensures fine {
        AreFine b.old → IsAddress b.old to × IsStorable b.old width value → Refines b.old b.new
    }
    ensures exists { StaysIndexed b.old b.new }
    ensures flows { KeepsFlow b.old b.new }
{
    let source = source_of(b, value, width);
    if source != ANY {
        b.push(to.op(Kind::Store, width, 8, source));
    }
}

#[inline(always)]
fn source_of(b: &Builder, value: Value, width: u8) -> Value
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures meaning { Has b.now value → IsSource b.now value width result }
    ensures fine { AreFine b.now → IsStorable b.now width value → IsStorable b.now width result }
    ensures exists { ValueExists b.now result }
{
    let low = bytes::low_bytes(b, value, width);
    let source = b.at(low);
    if source.width != width {
        low
    } else if source.kind == Kind::ToFloat {
        source.a
    } else if source.kind == Kind::FromFloat {
        source.a
    } else {
        low
    }
}
