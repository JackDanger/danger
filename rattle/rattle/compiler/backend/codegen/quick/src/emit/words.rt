// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations on words. Those that give a register give the one with the result.

ghost {
  from Rattle.flat.specs.Internal.Writing.Calculated use
    Applies, CanCombine, CanWeigh, Clears, Combines, IsWord, Raises, TakesFlag, Turns, Weighs
};
ghost {
  from Rattle.flat.specs.Internal.Writing.Effects use
    Compares, Computes, ComputesWith, IsGiven, IsTarget, LeavesLowHalf, Suits, Writes
};
ghost { from Rattle.flat.specs.Internal.Writing.Forms use IsScaleFor, IsSize };
ghost { from Rattle.flat.types use emit-Place as Places };
ghost { from Rattle.flat_ir.specs.Program use Program, op_at, symbol_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds, Op as Ops };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };

use crate::emit::Place;
use crate::emit::places::{fetch, fetch_as, in_register, is_in, small, source};
use crate::encode::{Encoder, Rm, control, direct, memory, words};
use flat_ir::*;
use object::Symbol;

#[inline(always)]
#[total]
fn is_zero(place: Place) -> bool
    ensures { IsTrue result → place ≡ Places.Constant 0 }
{
    matches!(place, Place::Constant(0))
}

fn alu<level l>(out: &mut Encoder, operator: u8, width: u8, to: u8, from: Place)
where
    l >= 1,
    logic l
    ensures {
        IsIn operator [ 0, 1, 4, 5, 6 ] × IsSize width × ((to < 16) × ¬ (to ≡ 11)) × IsWord from
        → Writes out.old out.new (Applies operator width to from)
    }
{
    if let Some(word) = small(from, width) {
        return words::immediate(out, operator, width, direct(to), word);
    }
    let rm = source(out, from, R11);
    words::alu(out, operator, width, to, rm);
}

fn shift<level l>(out: &mut Encoder, operator: u8, width: u8, register: u8, count: u8)
where
    l >= 1,
    logic l
    ensures {
        IsIn operator [ 0, 4, 5, 7 ] × IsSize width × (register < 16) × (count % 64 < 8 * width)
        → Writes out.old out.new (Turns operator width register count)
    }
{
    let count = count % 64;
    if count > 0 {
        words::shift(out, operator, width, register, count);
    }
}

/// Leaves some low bytes in a register, that many bytes up.
pub fn low_part<level l>(out: &mut Encoder, to: u8, from: Place, width: u8, up: u8)
where
    l >= 1,
    logic l
    requires { (width ≤ 8) × (up < 8) }
    ensures {
        (to < 16) × IsWord from × ((0 < width) × (width ≤ 8)) × (up < 8)
        → Writes out.old out.new (Raises to from width up)
    }
{
    if let Place::Constant(word) = from {
        return fetch(
            out,
            to,
            Place::Constant(shifted_up(word & mask(width), up * 8)),
        );
    }
    if width + up >= 8 {
        fetch(out, to, from);
    } else if width.is_power_of_two() {
        let rm = source(out, from, to);
        words::extend(out, to, rm, width, false);
    } else {
        fetch(out, to, from);
        shift(out, SHL, 8, to, 64 - width * 8);
        return shift(out, SHR, 8, to, 64 - width * 8 - up * 8);
    }
    shift(out, SHL, 8, to, up * 8);
}

/// Leaves the word in `r11` without some of its bytes, and without those above unless it keeps
/// them.
fn clear<level l>(out: &mut Encoder, word: Place, start: u8, width: u8, keeps: bool)
where
    l >= 1,
    logic l
    requires { start + width ≤ 8 }
    ensures {
        IsWord word × (0 < width) × (start + width ≤ 8) × ((0 < start) ⊎ IsTrue keeps)
        → Writes out.old out.new (Clears word start width keeps)
    }
{
    if !keeps {
        return low_part(out, R11, word, start, 0);
    }
    // Rotate the old bytes to the bottom, shift them out, and rotate back.
    fetch(out, R11, word);
    shift(out, 0, 8, R11, 64 - start * 8);
    shift(out, SHR, 8, R11, width * 8);
    shift(out, 0, 8, R11, (start + width) * 8);
}

/// `classes` are those of the word and the part.
pub fn insert<level l>(
    out: &mut Encoder,
    op: Op,
    classes: (u8, u8),
    word: Place,
    part: Place,
    to: u8,
) -> u8
where
    l >= 1,
    logic l
    requires { (0 < op.width) × (op.x + op.width ≤ 8) }
    ensures {
        (program : Program)
        → IsGiven program op word part
          × IsTarget program op to
          × (op.kind ≡ Kinds.Insert)
          × (classes ≡ ((op_at program op.a).class, (op_at program op.b).class))
        → Writes out.old out.new (Computes program op word part to result)
    }
{
    let is_clean = classes.0 <= op.x;
    let to = if is_in(word, to) { RAX } else { to };
    let is_whole = op.d != 0 || classes.1 <= op.width;
    low_part(out, to, part, if is_whole { 8 } else { op.width }, op.x);

    if is_clean {
        if !is_zero(word) {
            alu(out, OR, 8, to, word);
        }
        return to;
    }
    clear(out, word, op.x, op.width, op.d == 0);
    alu(out, OR, 8, to, Place::Register(R11));
    to
}

#[inline(always)]
pub fn extend<level l>(out: &mut Encoder, op: Op, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (second : Places)
        → IsGiven program op value second × IsTarget program op to × (op.kind ≡ Kinds.Extend)
        → Writes out.old out.new (Computes program op value second to to)
    }
{
    let from = source(out, value, RAX);
    words::extend(out, to, from, op.width, op.x != 0);
}

pub fn compare<level l>(out: &mut Encoder, width: u8, left: Place, right: Place)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (op : Ops)
        → IsGiven program op left right
          × ((op.kind ≡ Kinds.Compare) ⊎ (op.kind ≡ Kinds.Branch))
          × (width ≡ op.width)
          × (¬ ((op_at program op.a).class ≡ 16) × ¬ ((op_at program op.b).class ≡ 16))
          × (width ≡ 1 → (op_at program op.b).kind ≡ Kinds.Constant)
        → Writes out.old out.new (Compares program op left right)
    }
{
    weigh(out, width, left, right);
}

pub fn weigh<level l>(out: &mut Encoder, width: u8, left: Place, right: Place)
where
    l >= 1,
    logic l
    ensures { CanWeigh left right width → Writes out.old out.new (Weighs left right width) }
{
    let first = left;
    if let Place::Register(own) = first
        && is_zero(right)
    {
        words::test(out, width, own);
    } else if let Some(word) = small(right, width) {
        let rm = source(out, left, RAX);
        words::immediate(out, CMP, width, rm, word);
    } else {
        let left = in_register(out, left, RAX);
        let rm = source(out, right, R11);
        words::alu(out, CMP, width, left, rm);
    }
}

/// Whether the flags meet the condition. A byte is merged with what its register had, so that is
/// cleared first, and waits for nothing.
pub fn from_flags<level l>(out: &mut Encoder, condition: u8, to: u8)
where
    l >= 1,
    logic l
    ensures { (condition < 16) × (to < 16) → Writes out.old out.new (TakesFlag condition to) }
{
    words::constant(out, to, 0);
    words::set_byte(out, condition, to);
}

/// An `Alu` or a `Multiply`.
pub fn binary<level l>(out: &mut Encoder, op: Op, left: Place, right: Place, to: u8) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op left right
          × IsTarget program op to
          × ((op.kind ≡ Kinds.Alu) ⊎ (op.kind ≡ Kinds.Multiply))
        → Writes out.old out.new (Computes program op left right to result)
    }
{
    if op.kind == Kind::Multiply
        && let Some(word) = small(right, op.width)
    {
        if let Place::Register(factor) = left
            && let Some(scale) = scale_for(word)
        {
            let scaled = Rm {
                base: factor,
                index: factor,
                scale,
                offset: 0,
            };
            words::lea(out, op.width, to, scaled);
            return to;
        }
        let from = source(out, left, RAX);
        words::multiply_by(out, op.width, to, from, word);
        return to;
    }
    let (first, second) = (left, right);
    if op.kind == Kind::Alu
        && op.x == ADD
        && let Place::Register(base) = first
        && base != to
    {
        if let Some(word) = small(right, op.width) {
            words::lea(out, op.width, to, memory(base, low(word)));
            return to;
        } else if let Place::Register(index) = second
            && index != to
        {
            words::lea(
                out,
                op.width,
                to,
                Rm {
                    base,
                    index,
                    scale: 0,
                    offset: 0,
                },
            );
            return to;
        }
    }

    if op.x != SUB && is_better_first(right, left, op.width, to) {
        in_place(out, op, right, left, to)
    } else {
        in_place(out, op, left, right, to)
    }
}

/// An address adds a register to 2, 4 or 8 times itself, which is quicker than a product.
#[inline(always)]
#[total]
fn scale_for(word: u64) -> Option<u8>
    ensures { IfSome result (IsScaleFor word) }
{
    match word {
        3 => Some(1),
        5 => Some(2),
        9 => Some(3),
        _ => None,
    }
}

/// Whether it is cheaper to start from this operand than from the other.
#[inline(always)]
fn is_better_first(operand: Place, other: Place, width: u8, to: u8) -> bool {
    let is_large = matches!(operand, Place::Constant(_))
        && small(operand, width).is_none()
        && !is_in(other, to);
    is_in(operand, to) || is_large
}

/// Fetches the left operand, and applies the right one to it.
#[inline(always)]
fn in_place<level l>(out: &mut Encoder, op: Op, left: Place, right: Place, to: u8) -> u8
where
    l >= 1,
    logic l
    ensures target { (result ≡ to) ⊎ (result ≡ 0) }
    ensures combines {
        CanCombine op left right to → Writes out.old out.new (Combines op left right to result)
    }
{
    let to = if !is_in(right, to) || is_in(left, to) {
        to
    } else {
        RAX
    };
    fetch_as(out, to, left, op.width);

    if op.kind == Kind::Alu {
        alu(out, op.x, op.width, to, right);
    } else {
        let from = source(out, right, R11);
        words::multiply(out, op.width, to, from);
    }
    to
}

pub fn address_of<level l>(out: &mut Encoder, symbol: Symbol, is_local: bool, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (op : Ops) (first second : Places)
        → IsGiven program op first second
          × IsTarget program op to
          × (op.kind ≡ Kinds.Symbol)
          × (symbol ≡ symbol_at program op.c)
          × (IsTrue is_local ↔ ¬ (op.x ≡ 0))
        → Writes out.old out.new (Computes program op first second to to)
    }
{
    control::address_of(out, to, symbol);
    if is_local {
        alu(out, ADD, 8, to, Place::Register(14));
    }
}

pub fn shift_by_constant<level l>(out: &mut Encoder, op: Op, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (second : Places)
        → IsGiven program op value second
          × IsTarget program op to
          × (op.kind ≡ Kinds.Shift)
          × (op.b ≡ 0)
        → Writes out.old out.new (Computes program op value second to to)
    }
{
    fetch_as(out, to, value, op.width);
    shift(out, op.x, op.width, to, byte(op.d));
}

pub fn rotate<level l>(out: &mut Encoder, op: Op, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (second : Places)
        → IsGiven program op value second × IsTarget program op to × (op.kind ≡ Kinds.Rotate)
        → Writes out.old out.new (Computes program op value second to to)
    }
{
    fetch_as(out, to, value, op.width);
    shift(out, 0, op.width, to, byte(op.d));
}

pub fn shift_by_value<level l>(out: &mut Encoder, op: Op, value: Place, count: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op value count
          × IsTarget program op to
          × (op.kind ≡ Kinds.Shift)
          × ¬ (op.b ≡ 0)
        → Writes out.old out.new (Computes program op value count to to)
    }
{
    let (from, count) = (source(out, value, RAX), in_register(out, count, R11));
    words::shift_by(out, op.x, op.width, to, from, count);
}

pub fn count<level l>(out: &mut Encoder, op: Op, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (second : Places)
        → IsGiven program op value second × IsTarget program op to × (op.kind ≡ Kinds.Count)
        → Writes out.old out.new (Computes program op value second to to)
    }
{
    if op.x == SWAP_BYTES {
        fetch_as(out, to, value, op.width);
        return words::swap_bytes(out, op.width, to);
    }
    let from = source(out, value, RAX);
    words::count(out, op.x, op.width, to, from);
}

pub fn multiply_high<level l>(out: &mut Encoder, op: Op, left: Place, right: Place) -> u8
where
    l >= 1,
    logic l
    ensures computes {
        (program : Program) (to : ℕ)
        → IsGiven program op left right × IsTarget program op to × (op.kind ≡ Kinds.MultiplyHigh)
        → Writes out.old out.new
            λ lines. Computes program op left right to 2 lines × LeavesLowHalf left right lines
    }
    ensures result { result ≡ 2 }
{
    let from = source(out, left, R11);
    fetch(out, RAX, right);
    words::wide(out, product_by(op.x), 8, from);
    RDX
}

#[inline(always)]
#[total]
fn product_by(how: u8) -> u8
    ensures { result ≡ cond (eqb how 1) 5 4 }
{
    if how == SIGNED { 5 } else { 4 }
}

pub fn divide<level l>(out: &mut Encoder, op: Op, left: Place, right: Place) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (to : ℕ)
        → IsGiven program op left right × IsTarget program op to × (op.kind ≡ Kinds.Divide)
        → Writes out.old out.new (Computes program op left right to result)
    }
{
    fetch(out, R11, right);
    fetch(out, RAX, left);
    if op.x & SIGNED == 0 {
        fetch(out, RDX, Place::Constant(0));
    } else {
        words::spread_sign(out);
    }
    words::wide(out, (op.x & SIGNED) + 6, op.width, direct(R11));
    if op.x & REMAINDER == 0 { RAX } else { RDX }
}

pub fn divide_long<level l>(out: &mut Encoder, low: Place, divisor: Place, high: Place) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (op : Ops) (to : ℕ)
        → IsGiven program op low divisor
          × Suits program op.c high
          × IsTarget program op to
          × (op.kind ≡ Kinds.DivideLong)
        → Writes out.old out.new (ComputesWith program op low divisor high to result)
    }
{
    fetch(out, R11, divisor);
    fetch(out, RAX, low);
    fetch(out, RDX, high);
    words::wide(out, 6, 8, direct(R11));
    RAX
}
