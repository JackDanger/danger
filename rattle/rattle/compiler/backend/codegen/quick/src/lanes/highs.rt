// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The upper halves of products of 16 bits, which the processor has an instruction for.

ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Operating.Tops use AreUppers, IsExtended, IsUpper };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::Builder;
use crate::lanes::tops::{is_on, is_spread};
use flat_ir::*;

/// The vectors whose lanes were widened, multiplied and moved down by their own width.
pub fn factors(b: &Builder, low: Value, high: Value) -> Option<(Value, Value)>
    requires { IsIndexed b.now × ValueExists b.now low × ValueExists b.now high }
    ensures meaning { IfSome result λ it. AreUppers b.now low high it.0 it.1 }
    ensures exists { IfSome result λ it. ValueExists b.now it.0 × ValueExists b.now it.1 }
{
    let (x, y) = upper(b, low, LANE_UNPACK_LOW)?;
    let (other, last) = upper(b, high, LANE_UNPACK_HIGH)?;
    if x == other && y == last {
        Some((x, y))
    } else {
        None
    }
}

fn upper(b: &Builder, value: Value, code: u8) -> Option<(Value, Value)>
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures meaning { IfSome result λ it. IsUpper b.now value code it.0 it.1 }
    ensures exists { IfSome result λ it. ValueExists b.now it.0 × ValueExists b.now it.1 }
{
    let moved = b.at(value);
    let product = b.at(moved.a);
    if moved.kind != Kind::LanesBy
        || moved.x != SHR && moved.x != SAR
        || moved.width != 4
        || moved.d != 16
        || !is_on(product, LANE_MULTIPLY, 4)
    {
        return None;
    }
    let x = extended(b, product.a, code)?;
    let y = extended(b, product.b, code)?;
    Some((x, y))
}

fn extended(b: &Builder, value: Value, code: u8) -> Option<Value>
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures meaning { IfSome result (IsExtended b.now value code) }
    ensures exists { IfSome result (ValueExists b.now) }
{
    let wide = b.at(value);
    let signs = b.at(wide.b);
    if is_on(wide, code, 2)
        && is_on(signs, LANE_GREATER, 2)
        && signs.b == wide.a
        && is_spread(b, signs.a, 8, 0)
        && b.at(signs.a).a != ANY
    {
        Some(wide.a)
    } else {
        None
    }
}
