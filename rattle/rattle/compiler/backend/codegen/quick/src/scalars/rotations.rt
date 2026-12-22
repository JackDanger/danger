// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rotations of 4 or 8 bytes.

ghost { from Rattle.flat.specs.Adding use Appends, Has, ideal };
ghost {
  from Rattle.flat.specs.Internal.Composed use
    IsTurn, Rotates, RotatesBy, ShiftsBothWays, turns, ways
};
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, AreWords, IsSide, IsWide, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith };
ghost { from Rattle.flat.specs.Internal.Scalars use Calculates, Grows, IsWordType };
ghost { from Rattle.flat.specs.Internal.Types use HasWidth };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from RattleLemmas.Tests use IsTrue };

use super::in_mode;
use crate::builder::Builder;
use crate::data::{Lowerer, Type};
use crate::fold;
use crate::fold::arithmetic::{alu, shift};
use flat_ir::*;
use mir::{BinaryOp, Mode};

/// How far the operator turns 4 or 8 bytes to the left, or zero if that isn't known.
pub fn known_turn(b: &Builder, operator: BinaryOp, ty: Type, count: Value) -> u8
    requires { IsIndexed b.now × ValueExists b.now count }
    ensures { 0 < result → IsTurn b.now operator ty.size count result }
{
    let total = match ty.size {
        4 => 32,
        8 => 64,
        _ => return 0,
    };
    match (operator, fold::bits(b, count)) {
        (BinaryOp::RotateLeft, Some(bits)) => (bits % total) as u8,
        (BinaryOp::RotateRight, Some(bits)) => ((total - bits % total) % total) as u8,
        _ => 0,
    }
}

pub fn rotate(l: &mut Lowerer, ty: Type, value: Value, turn: u8) -> Value
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires sized { HasWidth ty }
    ensures meaning {
        Has l.old.b value
        → Calculates l.old l.new result (Rotates l.old.b l.new.b result ty value turn)
    }
    ensures fine {
        AreFine l.old.b
        → IsWordType ty × IsSide l.old.b false value × IsWide ty.size
        → (0 < turn) × (turn < 8 * ty.size)
        → Makes l.old.b l.new.b false result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let bits = push_rotation(&mut l.b, ty.width(), value, turn);
    in_mode(l, ty, Mode::Wrapping, bits)
}

/// Whether the operator turns 4 or 8 bytes.
pub fn turns_wide(operator: BinaryOp, ty: Type) -> bool
    ensures { IsTrue result → IsWide ty.size × (turns operator ≡ true) }
{
    matches!(operator, BinaryOp::RotateLeft | BinaryOp::RotateRight) && matches!(ty.size, 4 | 8)
}

/// A shift only reads the low bits of its count, so the count's opposite is the rest of the way.
pub fn rotate_by(l: &mut Lowerer, operator: BinaryOp, ty: Type, value: Value, count: Value) -> Value
    requires exist { IsBacked l.old × ValueExists l.old.b value × ValueExists l.old.b count }
    requires sized { HasWidth ty }
    ensures meaning {
        Has l.old.b value × Has l.old.b count
        → Calculates l.old l.new result (RotatesBy l.old.b l.new.b result ty operator value count)
    }
    ensures fine {
        AreFine l.old.b
        → IsWordType ty × AreWords l.old.b value count × IsWide ty.size
        → Makes l.old.b l.new.b false result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let zero = fold::constant(&mut l.b, 0);
    let opposite = alu(&mut l.b, SUB, 8, zero, count);
    let (up, down) = ways(operator, count, opposite);
    let bits = both_ways(&mut l.b, ty.width(), value, up, down);
    in_mode(l, ty, Mode::Wrapping, bits)
}

/// How far up, and how far down.
fn ways(operator: BinaryOp, count: Value, opposite: Value) -> (Value, Value)
    ensures { result ≡ ways operator count opposite }
{
    match operator {
        BinaryOp::RotateLeft => (count, opposite),
        _ => (opposite, count),
    }
}

fn both_ways(b: &mut Builder, width: u8, value: Value, up: Value, down: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value × ValueExists b.old up × ValueExists b.old down }
    ensures meaning {
        Has b.old value × Has b.old up × Has b.old down
        → Grows b.old b.new result × ShiftsBothWays b.old b.new result width value up down
    }
    ensures fine {
        AreFine b.old
        → AreWords b.old value up × AreWords b.old value down × IsWide width
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let high = shift(b, SHL, width, value, up);
    let low = shift(b, SHR, width, value, down);
    alu(b, OR, width, high, low)
}

fn push_rotation(b: &mut Builder, width: u8, value: Value, turn: u8) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Appends b.old b.new
          (record (ideal Kind.Rotate width 0 value 0 turn) { class = width })
          result
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old false value × IsWide width
        → (0 < turn) × (turn < 8 * width)
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(Op {
        d: turn as u32,
        ..op(Kind::Rotate, width, 0, width, value, ANY)
    })
}
