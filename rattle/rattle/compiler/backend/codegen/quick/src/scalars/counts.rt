// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators that count bits.

ghost { from Rattle.flat.specs.Adding use Appends, Has, ideal };
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, IsSide, IsWide, IsWidth, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Scalars use Counts, Grows };
ghost { from Rattle.flat_ir.specs.Program use is_among };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from Rattle.mid.types use UnOp };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::fold;
use crate::fold::arithmetic::alu;
use crate::fold::bytes::extend;
use flat_ir::*;

#[inline(always)]
pub fn count(b: &mut Builder, which: u8, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning { Appends b.old b.new (ideal Kind.Count width which value 0 0) result }
    ensures fine {
        AreFine b.old
        → IsSide b.old false value
          × IsWide width
          × IsTrue (is_among [ 0xB8, 0xBC, 0xBD, 0xC8 ] which)
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::Count, width, which, 8, value, ANY))
}

pub fn ones(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value
        → Grows b.old b.new result × Counts b.old b.new result UnOp.CountOnes width value
    }
    ensures fine {
        AreFine b.old → IsSide b.old false value × IsWidth width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if width >= 4 {
        return count(b, ONES, width, value);
    }
    let bits = extend(b, value, width, false);
    count(b, ONES, 4, bits)
}

pub fn leading_zeros(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value
        → Grows b.old b.new result × Counts b.old b.new result UnOp.LeadingZeros width value
    }
    ensures fine {
        AreFine b.old → IsSide b.old false value × IsWidth width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if width >= 4 {
        return count(b, LEADING_ZEROS, width, value);
    }
    let bits = extend(b, value, width, false);
    let zeros = count(b, LEADING_ZEROS, 4, bits);
    let unused = fold::constant(b, 32 - 8 * width as u64);
    alu(b, SUB, 4, zeros, unused)
}

/// A bit just above a narrow number stops the count.
pub fn trailing_zeros(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value
        → Grows b.old b.new result × Counts b.old b.new result UnOp.TrailingZeros width value
    }
    ensures fine {
        AreFine b.old → IsSide b.old false value × IsWidth width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if width >= 4 {
        return count(b, TRAILING_ZEROS, width, value);
    }
    let bits = extend(b, value, width, false);
    let above = fold::constant(b, bit_above(width));
    let stopped = alu(b, ADD, 4, bits, above);
    count(b, TRAILING_ZEROS, 4, stopped)
}

#[inline(always)]
#[total]
fn bit_above(width: u8) -> u64
    ensures {
        (width ≡ 1) ⊎ (width ≡ 2)
        → ((width ≡ 1) × (result ≡ 0x100)) ⊎ ((width ≡ 2) × (result ≡ 0x1_0000))
    }
{
    if width == 1 { 0x100 } else { 0x1_0000 }
}
