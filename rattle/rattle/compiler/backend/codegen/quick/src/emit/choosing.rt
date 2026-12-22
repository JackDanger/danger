// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What follows from a comparison with no branch: the choice between two words, and a carry.

ghost {
  from Rattle.flat.specs.Internal.Writing.Calculated use
    IsHeld, IsTestOf, MayFollow, Replaces, Weighs, left_place, right_place
};
ghost {
  from Rattle.flat.specs.Internal.Writing.Effects use
    ComputesWith, IsGiven, IsTarget, Suits, Writes, operand_for
};
ghost { from Rattle.flat.specs.Internal.Writing.Moving use FetchesQuietly, OffersQuietly, offered };
ghost { from Rattle.flat.types use emit-Place as Places };
ghost { from Rattle.flat_ir.specs.Program use Program, is_valid };
ghost { from Rattle.flat_ir.types use Kind as Kinds, Op as Ops };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };

use crate::emit::Place;
use crate::emit::places::{is_in, source};
use crate::emit::words::{from_flags, weigh};
use crate::encode::{Encoder, Rm, direct, memory, words};
use crate::fold::widened;
use flat_ir::*;

/// x86's number for the operator.
const ADD_WITH_CARRY: u8 = 2;

/// Gives the register with the result.
pub fn select<level l>(
    out: &mut Encoder,
    op: Op,
    if_set: Place,
    otherwise: Place,
    test: Place,
    to: u8,
) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op if_set otherwise
          × Suits program op.c test
          × IsTarget program op to
          × (op.kind ≡ Kinds.Select)
        → Writes out.old out.new (ComputesWith program op if_set otherwise test to result)
    }
{
    let condition = decide(out, op, if_set, otherwise, test);
    match (if_set, otherwise) {
        (Place::Constant(1), Place::Constant(0)) => {
            from_flags(out, condition, to);
            return to;
        }
        (Place::Constant(0), Place::Constant(1)) => {
            from_flags(out, condition ^ 1, to);
            return to;
        }
        _ => {}
    }
    if is_better_first(if_set, otherwise, to) {
        replace_if(out, condition ^ 1, to, if_set, otherwise);
    } else {
        replace_if(out, condition, to, otherwise, if_set);
    }
    to
}

/// The comparison leaves its answer in the carry.
pub fn carry<level l>(out: &mut Encoder, word: Place, left: Place, right: Place, to: u8) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (op : Ops)
        → IsGiven program op word left
          × Suits program op.c right
          × IsTarget program op to
          × (op.kind ≡ Kinds.Carry)
        → Writes out.old out.new (ComputesWith program op word left right to result)
    }
{
    weigh(out, 8, left, right);
    fetch_quietly(out, to, word);
    words::immediate(out, ADD_WITH_CARRY, 8, direct(to), 0);
    to
}

/// Whether it is cheaper to start from this operand than from the other.
fn is_better_first(operand: Place, other: Place, to: u8) -> bool
    ensures yes { IsTrue result → MayFollow to operand other }
    ensures no { IsFalse result → MayFollow to other operand }
{
    is_in(operand, to) || matches!(operand, Place::Constant(_)) && !is_in(other, to)
}

/// Fetches the first, and then the second if the flags meet the condition.
fn replace_if<level l>(out: &mut Encoder, condition: u8, to: u8, first: Place, second: Place)
where
    l >= 1,
    logic l
    ensures {
        (condition < 16) × ((to < 16) × ¬ (to ≡ 4) × ¬ (to ≡ 11))
        → (IsHeld first × IsHeld second) × MayFollow to first second
        → Writes out.old out.new (Replaces condition to first second)
    }
{
    fetch_quietly(out, to, first);
    let from = source_quietly(out, second, R11);
    words::move_if(out, condition, to, from);
}

/// Gives the condition that the flags meet if the first operand is chosen.
fn decide<level l>(out: &mut Encoder, op: Op, first: Place, second: Place, third: Place) -> u8
where
    l >= 1,
    logic l
    ensures small { result < 16 }
    ensures tests {
        (op.kind ≡ Kinds.Select) × (is_valid op ≡ true)
        → IsHeld first × IsHeld second × IsHeld third
        → Writes out.old out.new (IsTestOf op first second third result)
    }
{
    if op.x == 0 {
        test_byte(out, third);
        return NOT_EQUAL;
    }
    let (left, right) = (
        left_of(op, first, second, third),
        right_of(op, first, second, third),
    );
    weigh(out, op.width, left, right);
    op.x % 16
}

fn left_of(op: Op, first: Place, second: Place, third: Place) -> Place
    ensures { result ≡ left_place op first second third }
{
    match op.x / 16 {
        B_WITH_C => second,
        A_WITH_C => first,
        _ => third,
    }
}

fn right_of(op: Op, first: Place, second: Place, third: Place) -> Place
    ensures { result ≡ right_place op first second third }
{
    match op.x / 16 {
        C_WITH_D => Place::Constant(widened(op.d)),
        C_WITH_B => second,
        C_WITH_A => first,
        _ => third,
    }
}

/// Compares the low byte with zero.
fn test_byte<level l>(out: &mut Encoder, test: Place)
where
    l >= 1,
    logic l
    ensures { IsHeld test → Writes out.old out.new (Weighs test (Places.Constant 0) 1) }
{
    if let Place::Register(own) = test {
        words::test(out, 1, own);
    } else {
        let from = source(out, test, RAX);
        words::immediate(out, CMP, 1, from, 0);
    }
}

/// This keeps the flags.
fn fetch_quietly<level l>(out: &mut Encoder, to: u8, from: Place)
where
    l >= 1,
    logic l
    ensures { (to < 16) × IsHeld from → Writes out.old out.new (FetchesQuietly to from) }
{
    match from {
        Place::Register(own) if own == to => {}
        Place::Register(own) => words::mov(out, 8, to, direct(own)),
        Place::Slot(slot) => words::mov(out, 8, to, memory(RSP, slot)),
        Place::Frame(offset) => words::lea(out, 8, to, memory(RSP, offset)),
        Place::Constant(word) => words::constant(out, to, word),
    }
}

fn source_quietly<level l>(out: &mut Encoder, from: Place, scratch: u8) -> Rm
where
    l >= 1,
    logic l
    ensures operand { result ≡ operand_for (offered from scratch) }
    ensures offers { scratch < 16 → Writes out.old out.new (OffersQuietly from scratch) }
{
    match from {
        Place::Register(own) => direct(own),
        Place::Slot(slot) => memory(RSP, slot),
        _ => {
            fetch_quietly(out, scratch, from);
            direct(scratch)
        }
    }
}
