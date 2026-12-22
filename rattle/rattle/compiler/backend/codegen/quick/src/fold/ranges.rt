// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparisons that the size of an operand settles, or how it was made.

ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed, MayAdd, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, IsTest };
ghost { from Rattle.flat.specs.Internal.Shape use has_label };
ghost { from Rattle.flat.specs.Parts use IsDistance, IsMovedFrom, IsOnlyAnswer, Tests };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::Builder;
use crate::fold::{self, widened};
use flat_ir::*;

/// The answer as a constant, if the first operand leaves only one.
pub fn settled(b: &Builder, test: Op) -> Op
    requires { IsIndexed b.now × MayAdd b.now test }
    ensures meaning {
        (condition width left right : ℕ)
        → Tests b.now condition width left right test
        → Tests b.now condition width left right result
    }
    ensures fine { AreFine b.now → IsTest b.now test → IsTest b.now result }
    ensures plain { has_label test.kind ≡ false → has_label result.kind ≡ false }
    ensures exists { MayAdd b.now result }
{
    if test.kind == Kind::Compare
        && let Some(bits) = fold::bits(b, test.b)
    {
        let most = mask(b.at(test.a).class.min(test.width));
        if let Some(answer) = only_answer(test.x, most, bits & mask(test.width)) {
            return Op {
                class: 1,
                ..marker(Kind::Constant, answer as u32, 0)
            };
        } else if test.width == 8
            && test.x >= BELOW
            && let Some(number) = distance(b, test.a)
        {
            return Op {
                class: 1,
                ..marker(Kind::Constant, holds(test.x, number, bits) as u32, 0)
            };
        }
    }
    test
}

/// The value, if it is the difference of two places that one word leads to, as the length of
/// `&bytes[i..i + 8]` is.
fn distance(b: &Builder, value: Value) -> Option<u64>
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IfSome result (IsDistance b.now value) }
{
    let op = b.at(value);
    if !matches!(op.kind, Kind::Alu) || op.x != SUB || op.width != 8 {
        return None;
    }
    let (end, start) = (moved_from(b, op.a), moved_from(b, op.b));
    if end.0 == start.0 {
        Some(end.1.wrapping_sub(start.1))
    } else {
        None
    }
}

/// A word, and how far past it this one is.
#[inline(always)]
fn moved_from(b: &Builder, value: Value) -> (Value, u64)
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IsMovedFrom b.now value result.0 result.1 }
{
    let op = b.at(value);
    if matches!(op.kind, Kind::Address) && op.b == ANY {
        (op.a, widened(op.d))
    } else {
        (value, 0)
    }
}

/// For any first operand up to `most`.
#[inline(always)]
fn only_answer(condition: u8, most: u64, number: u64) -> Option<bool>
    ensures { IfSome result (IsOnlyAnswer condition most number) }
{
    match condition {
        BELOW | NOT_EQUAL if most < number => Some(true),
        ABOVE_OR_EQUAL | EQUAL if most < number => Some(false),
        BELOW_OR_EQUAL if most <= number => Some(true),
        ABOVE if most <= number => Some(false),
        BELOW if number == 0 => Some(false),
        ABOVE_OR_EQUAL if number == 0 => Some(true),
        _ => None,
    }
}
