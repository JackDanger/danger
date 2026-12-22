// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of a number against itself.

ghost { from Rattle.flat.specs.Adding use Has };
ghost {
  from Rattle.flat.specs.Internal.Existing use
    IsIndexed, LabelExists, MayAdd, StaysIndexed, ValueExists
};
ghost { from Rattle.flat.specs.Internal.Fine use AreCompared, AreFine, IsTest, Refines };
ghost { from Rattle.flat.specs.Internal.Flow use JumpsTo };
ghost { from Rattle.flat.specs.Internal.Shape use has_label };
ghost { from Rattle.flat.specs.Parts use Branches, IsAdded, Tests };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::Builder;
use crate::fold::bytes;
use flat_ir::*;

/// As [`bytes::test`], which always compares a first operand that isn't a constant.
#[inline(always)]
pub fn test_or_answer(b: &Builder, condition: u8, width: u8, left: Value, right: Value) -> Op
    requires { IsIndexed b.now × ValueExists b.now left × ValueExists b.now right }
    ensures meaning {
        Has b.now left → Has b.now right → Tests b.now condition width left right result
    }
    ensures fine {
        AreFine b.now → AreCompared b.now condition width left right → IsTest b.now result
    }
    ensures plain { has_label result.kind ≡ false }
    ensures exists { MayAdd b.now result }
{
    match answer(b, condition, left, right) {
        Some(known) => known,
        None => bytes::test(b, condition, width, left, right),
    }
}

/// As [`Builder::branch`].
#[inline(always)]
pub fn branch_if_open(
    b: &mut Builder,
    condition: u8,
    width: u8,
    left: Value,
    right: Value,
    label: Label,
)
    requires {
        IsIndexed b.old × ValueExists b.old left × ValueExists b.old right × LabelExists b.old label
    }
    ensures meaning {
        Has b.old left → Has b.old right → Branches b.old b.new condition width left right label
    }
    ensures fine {
        AreFine b.old → AreCompared b.old condition width left right → Refines b.old b.new
    }
    ensures exists { StaysIndexed b.old b.new }
    ensures flows { JumpsTo b.old b.new label }
{
    if !b.is_reached {
        return;
    }
    let Some(known) = answer(b, condition, left, right) else {
        return b.branch(condition, width, left, right, label);
    };
    if known.c == 0 {
        return;
    }
    b.jump(label);
}

#[inline(always)]
fn answer(b: &Builder, condition: u8, left: Value, right: Value) -> Option<Op>
    requires { IsIndexed b.now × ValueExists b.now left × ValueExists b.now right }
    ensures meaning {
        Has b.now left
        → Has b.now right
        → IfSome result λ it. (width : _) → Tests b.now condition width left right it
    }
    ensures kind { IfSome result λ it. it.kind ≡ Kind.Constant }
    ensures fine { AreFine b.now → IfSome result (IsTest b.now) }
    ensures exists { IfSome result (MayAdd b.now) }
{
    if added(b, left) != added(b, right)
        || condition < BELOW
        || b.at(left).class == FLOAT
        || b.at(right).class == FLOAT
    {
        return None;
    }
    let truth = holds(condition, 0, 0);
    Some(Op {
        class: 1,
        ..marker(Kind::Constant, truth as u32, 0)
    })
}

/// `b` for `(a + b) - a`. It is the same number, but the difference points where `a` does.
#[inline(always)]
fn added(b: &Builder, value: Value) -> Value
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IsAdded (program_of b.now) value result }
{
    let rest = b.at(value);
    if !is_long(rest, SUB) {
        return value;
    }
    let sum = b.at(rest.a);
    if !is_long(sum, ADD) || sum.a != rest.b {
        return value;
    }
    sum.b
}

#[inline(always)]
fn is_long(op: Op, operator: u8) -> bool
    ensures { result ≡ true → (op.kind ≡ Kind.Alu) × (op.x ≡ operator) × (op.width ≡ 8) }
{
    matches!(op.kind, Kind::Alu) && op.x == operator && op.width == 8
}
