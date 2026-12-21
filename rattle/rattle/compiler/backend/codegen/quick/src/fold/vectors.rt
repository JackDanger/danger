// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on vectors, which count as floats.

ghost { from Rattle.flat.specs.Adding use Appends, access, ideal };
ghost {
  from Rattle.flat.specs.Internal.Existing use
    AddressExists, GivesExisting, IsIndexed, StaysIndexed, ValueExists
};
ghost {
  from Rattle.flat.specs.Internal.Fine use
    AreFine, IsAddress, IsLane, IsSide, IsWidth, Makes, Refines
};
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Parts use StoresVector };
ghost { from Rattle.flat_ir.specs.Operators use is_wide };
ghost { from Rattle.flat_ir.specs.Program use has_lanes, is_among, takes_constant };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::fold::Address;
use flat_ir::*;

pub fn load(b: &mut Builder, from: Address) -> Value
    requires { IsIndexed b.old × AddressExists b.old from }
    ensures meaning { Appends b.old b.new (access from Kind.Load 16 16 0) result }
    ensures fine { AreFine b.old → IsAddress b.old from → Makes b.old b.new true result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(from.op(Kind::Load, VECTOR_BYTES, FLOAT, 0))
}

pub fn store(b: &mut Builder, to: Address, value: Value)
    requires { IsIndexed b.old × AddressExists b.old to × ValueExists b.old value }
    ensures meaning { StoresVector b.old b.new to value }
    ensures fine {
        AreFine b.old → IsAddress b.old to × IsSide b.old true value → Refines b.old b.new
    }
    ensures exists { StaysIndexed b.old b.new }
    ensures flows { KeepsFlow b.old b.new }
{
    if value != ANY {
        b.push(to.op(Kind::Store, VECTOR_BYTES, 8, value));
    }
}

pub fn lanes(b: &mut Builder, operator: u8, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Appends b.old b.new
          (record (ideal Kind.Lanes width operator left right 0) { class = 16 })
          result
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true left × IsSide b.old true right × IsTrue (has_lanes operator width)
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::Lanes, width, operator, FLOAT, left, right))
}

/// In each lane of floats, rounded once.
pub fn mul_add(b: &mut Builder, width: u8, left: Value, right: Value, addend: Value) -> Value
    requires {
        IsIndexed b.old
        × ValueExists b.old left
        × ValueExists b.old right
        × ValueExists b.old addend
    }
    ensures meaning {
        Appends b.old b.new
          (record (ideal Kind.FloatMulAdd width 1 left right 0) { class = 16; c = addend })
          result
    }
    ensures fine {
        AreFine b.old
        → (IsSide b.old true left × IsSide b.old true right × IsSide b.old true addend)
          × IsTrue (is_wide width)
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(Op {
        c: addend,
        ..op(Kind::FloatMulAdd, width, 1, FLOAT, left, right)
    })
}

pub fn lanes_by(b: &mut Builder, operator: u8, width: u8, vector: Value, constant: u8) -> Value
    requires { IsIndexed b.old × ValueExists b.old vector }
    ensures meaning {
        Appends b.old b.new
          (record (ideal Kind.LanesBy width operator vector 0 constant) { class = 16 })
          result
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true vector
          × IsTrue (takes_constant (ideal Kind.LanesBy width operator vector 0 constant))
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(Op {
        d: constant as u32,
        ..op(Kind::LanesBy, width, operator, FLOAT, vector, ANY)
    })
}

pub fn broadcast(b: &mut Builder, width: u8, word: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old word }
    ensures meaning {
        Appends b.old b.new (record (ideal Kind.Broadcast width 0 word 0 0) { class = 16 }) result
    }
    ensures fine {
        AreFine b.old → IsSide b.old false word × IsWidth width → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::Broadcast, width, 0, FLOAT, word, ANY))
}

pub fn signs(b: &mut Builder, width: u8, vector: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old vector }
    ensures meaning {
        Appends b.old b.new (record (ideal Kind.Signs width 0 vector 0 0) { class = 2 }) result
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true vector × IsTrue (is_among [ 1, 4, 8 ] width)
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::Signs, width, 0, 2, vector, ANY))
}

/// Of sixteen bytes, and flipped unless `how` is zero.
pub fn tops(b: &mut Builder, how: u8, vector: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old vector }
    ensures meaning {
        Appends b.old b.new (record (ideal Kind.Signs 1 how vector 0 0) { class = 2 }) result
    }
    ensures fine { AreFine b.old → IsSide b.old true vector → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::Signs, 1, how, 2, vector, ANY))
}

pub fn get_lane(b: &mut Builder, width: u8, lane: u8, vector: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old vector }
    ensures meaning {
        Appends b.old b.new
          (record (ideal Kind.GetLane width lane vector 0 0) { class = width })
          result
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true vector × IsLane width lane
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::GetLane, width, lane, width, vector, ANY))
}

pub fn set_lane(b: &mut Builder, width: u8, lane: u8, vector: Value, word: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old vector × ValueExists b.old word }
    ensures meaning {
        Appends b.old b.new
          (record (ideal Kind.SetLane width lane vector word 0) { class = 16 })
          result
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true vector × IsSide b.old false word × IsLane width lane
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::SetLane, width, lane, FLOAT, vector, word))
}
