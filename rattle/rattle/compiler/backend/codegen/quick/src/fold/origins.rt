// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where the bytes of a word came from.

ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Parts use AreBothFrom, ComesFrom, MovesDown };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use flat_ir::*;

/// A word and the byte at which a part of it starts.
type Origin = (Value, u8);

/// The word whose low bytes both `word` and, from `start` on, the part were taken from.
pub fn of_both(b: &Builder, word: Value, start: u8, width: u8, part: Value) -> Option<Value>
    requires { IsIndexed b.now × ValueExists b.now word × ValueExists b.now part }
    ensures found { IfSome result (AreBothFrom (program_of b.now) word start width part) }
    ensures exists { IfSome result (ValueExists b.now) }
{
    let (source, from) = origin(b, part, width);
    if from != start {
        return None;
    }
    let (other, first) = origin(b, word, start);
    if other == source && first == 0 {
        Some(source)
    } else {
        None
    }
}

/// A byte of a half of a word is four steps from it.
fn origin(b: &Builder, value: Value, width: u8) -> Origin
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures found { ComesFrom (program_of b.now) value width result.0 result.1 }
    ensures exists { ValueExists b.now result.0 }
{
    let near = earlier(b, earlier(b, (value, 0), width), width);
    earlier(b, earlier(b, near, width), width)
}

#[inline(always)]
fn earlier(b: &Builder, from: Origin, width: u8) -> Origin
    requires { IsIndexed b.now × ValueExists b.now from.0 }
    ensures found {
        (value : ℕ)
        → ComesFrom (program_of b.now) value width from.0 from.1
        → ComesFrom (program_of b.now) value width result.0 result.1
    }
    ensures exists { ValueExists b.now result.0 }
{
    let (word, start) = from;
    let op = b.at(word);
    let end = start as u32 + width as u32;
    if matches!(op.kind, Kind::Extend) && end <= op.width as u32 {
        (op.a, start)
    } else if moves_down(op) && end + op.d / 8 <= 8 {
        (op.a, start + byte(op.d / 8))
    } else {
        from
    }
}

/// It shifts by whole bytes.
#[inline(always)]
pub fn moves_down(op: Op) -> bool
    ensures { IsTrue result → MovesDown op }
{
    matches!(op.kind, Kind::Shift)
        && op.x == SHR
        && op.width == 8
        && op.b == ANY
        && op.d % 8 == 0
        && op.d < 64
}
