// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations that the builder simplifies.

ghost {
  from Rattle.flat.specs.Adding use
    Computes, Has, IsAmongFirst, IsBits, IsByte, access, always, byte_constant
};
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat_ir.specs.Operators use widened };
ghost { from Rattle.flat_ir.specs.Words use plain };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

pub mod address;
pub mod alike;
pub mod arithmetic;
pub mod bytes;
pub mod choices;
mod origins;
mod overflow;
mod ranges;
pub mod selects;
pub mod storage;
pub mod vectors;
pub mod weaves;

use crate::builder::Builder;
use flat_ir::*;

/// `base + (index << scale) + offset`. The offset is signed.
#[derive(Clone, Copy)]
pub struct Address {
    pub base: Value,
    pub index: Value,
    pub scale: u8,
    pub offset: u32,
}

impl Address {
    #[inline(always)]
    fn plus(self, bytes: u32) -> Address
        ensures { result ≡ record self { offset = (self.offset + bytes) % 2 ^ 32 } }
    {
        Address {
            offset: self.offset.wrapping_add(bytes),
            ..self
        }
    }

    #[inline(always)]
    fn op(self, kind: Kind, width: u8, class: u8, c: u32) -> Op
        ensures { result ≡ access self kind width class c }
    {
        Op {
            kind,
            width,
            x: self.scale,
            class,
            a: self.base,
            b: self.index,
            c,
            d: self.offset,
        }
    }
}

#[inline(always)]
pub fn constant(b: &mut Builder, word: u64) -> Value
    requires { IsIndexed b.old }
    ensures meaning { Has b.old 0 → Computes b.old b.new result (always (plain word)) }
    ensures fine { AreFine b.old → Makes b.old b.new false result }
    ensures bits { IsBits b.new result word }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if word < 2
        && let Some(first) = among_first(b, low(word))
    {
        return first;
    }
    let class = if word < 256 {
        1
    } else if word >> 32 == 0 {
        4
    } else {
        8
    };
    b.push(Op {
        class,
        ..marker(Kind::Constant, low(word), low(word >> 32))
    })
}

#[inline(always)]
pub fn byte_constant(number: u32) -> Op
    ensures { result ≡ byte_constant number }
{
    Op {
        class: 1,
        ..marker(Kind::Constant, number, 0)
    }
}

/// The first two operations may be this constant. No jump comes before them, so any way has them.
fn among_first(b: &Builder, number: u32) -> Option<Value>
    requires { IsIndexed b.now }
    ensures meaning { IfSome result (IsAmongFirst b.now number) }
    ensures exists { IfSome result (ValueExists b.now) }
{
    if b.position() <= 2 || !matches!(b.at(1).kind, Kind::Constant) {
        None
    } else if is_byte(b.at(1), number) {
        Some(1)
    } else if is_byte(b.at(2), number) {
        Some(2)
    } else {
        None
    }
}

#[inline(always)]
fn is_byte(op: Op, number: u32) -> bool
    ensures { IsTrue result → IsByte op number }
{
    matches!(op.kind, Kind::Constant) && op.c == number && op.d == 0 && op.class == 1
}

#[inline(always)]
pub fn bits(b: &Builder, value: Value) -> Option<u64>
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IfSome result (IsBits b.now value) }
{
    let op = b.at(value);
    if op.kind == Kind::Constant {
        Some((op.d as u64) << 32 | op.c as u64)
    } else {
        None
    }
}

#[inline(always)]
pub fn widened(offset: u32) -> u64
    ensures { result ≡ widened offset }
{
    extended(offset as u64, 4, true)
}

#[inline(always)]
fn is_near(offset: u32, bytes: u64) -> bool
    ensures meaning {
        IsTrue result
        → widened ((offset + bytes % 2 ^ 32) % 2 ^ 32) ≡ (widened offset + bytes) % 2 ^ 64
    }
{
    fits(widened(offset).wrapping_add(bytes), 32)
}
