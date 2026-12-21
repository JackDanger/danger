// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test by which checked arithmetic finds a signed overflow, as one comparison.

ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Operating.Overflow use IsAluOf, IsUnder, TellsOverflow };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::fold;
use flat_ir::*;

/// Two words, and a width at which their difference overflows.
#[derive(Clone, Copy)]
pub struct Difference {
    pub from: Value,
    pub by: Value,
    pub width: u8,
}

/// A signed sum overflows if it went back while its second operand isn't negative, or the other
/// way around. Then taking that operand away again overflows too. A difference is alike.
pub fn signed(b: &Builder, back: Value, sign: Value) -> Option<Difference>
    requires { IsIndexed b.now × ValueExists b.now back × ValueExists b.now sign }
    ensures meaning { IfSome result (TellsOverflow b.now back sign) }
    ensures exists { IfSome result λ it. ValueExists b.now it.from × ValueExists b.now it.by }
{
    let (first, second) = (b.at(back), b.at(sign));
    if !matches!((first.kind, second.kind), (Kind::Compare, Kind::Compare)) {
        return None;
    } else if second.x != LESS || first.width != second.width || first.width < 4 {
        return None;
    } else if fold::bits(b, second.b) != Some(0) {
        return None;
    }

    let (from, more) = match first.x {
        LESS => (first.a, first.b),
        GREATER => (first.b, first.a),
        _ => return None,
    };
    let (by, width) = (second.a, first.width);
    let is_so = is_alu_of(b, from, width, ADD, more, by)
        || is_alu_of(b, from, width, ADD, by, more)
        || is_alu_of(b, more, width, SUB, from, by);
    if is_so {
        Some(Difference { from, by, width })
    } else {
        None
    }
}

fn is_alu_of(b: &Builder, value: Value, width: u8, operator: u8, left: Value, right: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IsTrue result → IsAluOf b.now value width operator left right }
{
    let op = b.at(under(b, value, width));
    matches!(op.kind, Kind::Alu)
        && op.x == operator
        && op.width >= width
        && op.a == left
        && op.b == right
}

/// A value whose low bytes are the same.
#[inline(always)]
fn under(b: &Builder, value: Value, width: u8) -> Value
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures meaning { IsUnder b.now value width result }
    ensures exists { ValueExists b.now result }
{
    let op = b.at(value);
    if matches!(op.kind, Kind::Extend) && op.width == width {
        op.a
    } else {
        value
    }
}
