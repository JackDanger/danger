// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An order of two keys, as a comparison of 128 bits or of two pairs is: `cmp` of the second keys
//! leaves a borrow, and `sbb` of the first keys takes it.

ghost { from Rattle.select_base.specs.Views use OperandOk };
ghost { from Rattle.x64_select.specs.At use Did, Ready as Ready_ };
ghost {
  from Rattle.x64_select.specs.Views use
    AsFlagged, KeysApart, KeysAt, KeysBy, KeysOf, KeysOk, keys_hold, keys_sub
};
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.Carry.Keys use below_cond };

use crate::cx::Cx;
use crate::ints::carry::{Borrow, borrow_of};
use crate::made::Flag;
use crate::{compare, cx, made, operand};
use machine::{Size, Width};
use mid::{Operand, Test};
use mid_func::operand::same_pair;
use support::word;
use x64::{AluOp, Cond};
use x64_support::negated;

/// The select gives 1 where `low` is below `high` at this size, the flag that `tie` tests where
/// they are equal, and else 0.
#[derive(Clone, Copy)]
pub struct Keys {
    pub s: Size,
    pub signed: bool,
    pub low: Operand,
    pub high: Operand,
    pub tie: Borrow,
    pub tie_w: Width,
    pub tie_at: u32,
}

fn ordered(s: Size, first: Flag, second: Flag, tie: Borrow) -> Option<Keys>
    ensures { KeysOf s first second tie result }
{
    let (low, high, signed) = match first.cond {
        mid::Cond::Ult | mid::Cond::Ule => (first.lhs, first.rhs, false),
        mid::Cond::Ugt | mid::Cond::Uge => (first.rhs, first.lhs, false),
        mid::Cond::Slt | mid::Cond::Sle => (first.lhs, first.rhs, true),
        mid::Cond::Sgt | mid::Cond::Sge => (first.rhs, first.lhs, true),
        mid::Cond::Eq | mid::Cond::Ne => return None,
    };
    Some(Keys {
        s,
        signed,
        low,
        high,
        tie,
        tie_w: second.w,
        tie_at: second.at,
    })
}

/// The keys of two flags that nothing else reads, where `apart` is what is taken if the two words
/// differ at this width and `tie` if not.
fn of_flags(
    cx: &mut Cx,
    apart: Operand,
    tie: Operand,
    w: Width,
    lhs: Operand,
    rhs: Operand,
    reader: u32,
) -> Option<Keys>
    requires { Ready_ cx.old × OperandOk cx.old apart × OperandOk cx.old tie }
    ensures { Did cx.old cx.new [] × KeysApart cx.new apart tie w lhs rhs result }
{
    let s = match w {
        Width::W32 => Size::S32,
        Width::W64 => Size::S64,
        _ => return None,
    };
    let first = made::by_set_for(cx, apart, reader)?;
    if first.w != w || !same_pair(first.lhs, first.rhs, lhs, rhs) {
        return None;
    }
    // A line above may read it too, as the high word of a sum does, which then takes it as a carry.
    let second = made::by_set_among(cx, tie, 0, reader)?;
    let borrow = borrow_of(second)?;
    ordered(s, first, second, borrow)
}

/// The keys of a select, at row `reader`, between two flags.
pub fn of_select(cx: &mut Cx, test: Test, yes: Operand, no: Operand, reader: u32) -> Option<Keys>
    requires { Ready_ cx.old × OperandOk cx.old yes × OperandOk cx.old no }
    ensures { Did cx.old cx.new [] × KeysBy cx.new test yes no result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return None;
    };
    match cond {
        mid::Cond::Ne => of_flags(cx, yes, no, w, lhs, rhs, reader),
        mid::Cond::Eq => of_flags(cx, no, yes, w, lhs, rhs, reader),
        _ => None,
    }
}

/// The keys of the select that made the operand, which is 0 or 1.
pub fn of_operand(cx: &mut Cx, operand: Operand) -> Option<Keys>
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × KeysAt cx.new operand result }
{
    let picked = made::by_select(cx, operand)?;
    of_select(cx, picked.test, picked.yes, picked.no, picked.at)
}

fn below_cond(signed: bool) -> Cond
    ensures { result ≡ below_cond signed }
{
    if signed { Cond::L } else { Cond::B }
}

/// `cmp` of the second keys and `sbb` of the first. Returns the condition under which `from` is
/// below `less`, or they are equal and the borrow is set.
fn subtract(cx: &mut Cx, k: Keys, from: Operand, less: Operand) -> Cond
    requires { Ready_ cx.old × KeysOk cx.old k × OperandOk cx.old from × OperandOk cx.old less }
    ensures { AsFlagged cx.old cx.new (keys_sub k from less) result }
{
    compare::in_order(cx, mid::Cond::Ult, k.tie_w, k.tie.a, k.tie.b, k.tie_at);
    let acc = cx.fresh();
    cx::materialize(cx, acc, from);
    operand::apply(cx, AluOp::Sbb, word::width_of(k.s), cx::rm(acc), less);
    below_cond(k.signed)
}

/// Compares, and returns the condition under which the select gives 1. Where the flag is the
/// opposite of the borrow, the keys change places and the answer is the opposite too.
pub fn compare(cx: &mut Cx, k: Keys) -> Cond
    requires { Ready_ cx.old × KeysOk cx.old k }
    ensures { AsFlagged cx.old cx.new (keys_hold k) result }
{
    if k.tie.below {
        subtract(cx, k, k.low, k.high)
    } else {
        negated(subtract(cx, k, k.high, k.low))
    }
}
