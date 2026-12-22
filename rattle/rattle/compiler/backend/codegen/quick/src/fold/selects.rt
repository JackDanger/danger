// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `Select` that compares its own operands, and so needs no flag in a register.

ghost { from Rattle.flat.specs.Adding use Computes, Has, selecting };
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, AreWords, IsSide, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Parts use IsShort, MakesTest };
ghost { from Rattle.flat_stages.specs.Building use result_of };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::Builder;
use crate::fold;
use crate::fold::bytes::select;
use flat_ir::*;

/// The first if the low byte of the test isn't zero, and otherwise the second.
pub fn choose(b: &mut Builder, test: Value, if_set: Value, otherwise: Value) -> Value
    requires {
        IsIndexed b.old
        × ValueExists b.old test
        × ValueExists b.old if_set
        × ValueExists b.old otherwise
    }
    ensures meaning {
        Has b.old test → Computes b.old b.new result (result_of (selecting test if_set otherwise))
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old false test × AreWords b.old if_set otherwise
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let compare = b.at(test);
    if compare.kind == Kind::Compare
        && b.at(compare.a).class != FLOAT
        && b.at(compare.b).class != FLOAT
    {
        let plain = op(Kind::Select, 8, 0, 8, if_set, otherwise);
        if let Some(own) = with_test(plain, compare, fold::bits(b, compare.b)) {
            return b.push(own);
        }
    }
    select(b, test, if_set, otherwise)
}

/// The `Select` that makes this comparison itself, if it has room for the operands. `known` is the
/// second operand, if that is a constant.
pub fn with_test(select: Op, compare: Op, known: Option<u64>) -> Option<Op>
    ensures { IfSome result (MakesTest select compare known) }
{
    let (form, c, d) = if let Some(number) = short(known, compare.width) {
        (C_WITH_D, compare.a, number)
    } else if compare.width == 1 {
        return None;
    } else if compare.a == select.b {
        (B_WITH_C, compare.b, 0)
    } else if compare.b == select.b {
        (C_WITH_B, compare.a, 0)
    } else if compare.a == select.a {
        (A_WITH_C, compare.b, 0)
    } else if compare.b == select.a {
        (C_WITH_A, compare.a, 0)
    } else {
        return None;
    };
    Some(Op {
        width: compare.width,
        x: 16 * form + compare.x % 16,
        c,
        d,
        ..select
    })
}

/// A signed number of 32 bits with the same low bytes.
fn short(known: Option<u64>, width: u8) -> Option<u32>
    ensures { IfSome result (IsShort known width) }
{
    let word = extended(known?, width, true);
    if fits(word, 32) {
        Some(low(word))
    } else {
        None
    }
}
