// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bytes that are read out of a word which was put together, as the fields of a small struct are,
//! come from the word that gave them.

ghost { from Rattle.machine.specs.Sizes use width as width_bits };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Holding, Live, Readable as Readable_, Valued, WalkOk, operand_word,
    out_of, word_of
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On, Zx };
ghost { from RattleLemmas.Widths use bytes };

use crate::walk::bytes::{Byte, Join, MAX_DEPTH, Order, before, is_swapped, origin, width_for};
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::values::{Values, def};
use crate::walk::{arith, chains};
use machine::{Size, Width};
use mid::{BinOp, Func, Inst, Operand, Reg};
use mid_func::operand::{imm, same};
use support::word;

fn is_join(out: &Func, v: &Values, word: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now word }
{
    match def(out, v, word) {
        Inst::Bin { op, .. } => op == BinOp::Or || op == BinOp::Add,
        _ => false,
    }
}

/// Whether the way from byte `nth` back to its origin leads through a join. A swap before it ends
/// the way, since the bytes of a swapped word are mostly put together again.
fn passes_join(out: &Func, v: &Values, word: Operand, nth: u32) -> bool
    requires { Readable_ out.now v.now × Live out.now word }
{
    if nth >= 8 {
        return false;
    }
    let mut at = Byte { word, nth };
    for counter in 0..MAX_DEPTH {
        let Some(earlier) = before(out, v, at) else {
            return false;
        };
        if is_join(out, v, at.word) {
            return true;
        }
        if is_swapped(out, v, at.word) {
            return false;
        }
        at = earlier;
    }
    false
}

/// Whether bytes `from .. from + len` of the word, but for zeros at the top, lie past a join and in
/// a row in one word. `field` decides; this only spares a line that would not be replaced its
/// register.
fn is_field(out: &Func, v: &Values, word: Operand, from: u32, len: u32) -> bool
    requires { Readable_ out.now v.now × Live out.now word }
{
    if from >= 8 || !passes_join(out, v, word, from) {
        return false;
    }
    let first = origin(out, v, Byte { word, nth: from });
    let read = !v.known_of(word).zeros >> (8 * from);
    let wanted = word::bytes(narrowest(read));
    for k in 1..if wanted < len { wanted } else { len } {
        if k >= 8 - from {
            return false;
        }
        let nth = from + k;
        let byte = origin(out, v, Byte { word, nth });
        if !same(byte.word, first.word) || byte.nth != first.nth + k {
            return false;
        }
    }
    true
}

fn narrowest(bits: u64) -> Width
    ensures { bits < 256 ^ bytes (width_bits result) }
{
    if bits <= 0xff {
        Width::W8
    } else {
        width_for(bits)
    }
}

/// The value of `word`, from one earlier word or from memory where its bytes lie in a row there,
/// and else `word`.
pub fn field(w: &mut Walk, dest: Dest, word: Operand) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) word }
    ensures { Valued w.old w.new dest (Holding word) (operand_word word) result }
{
    if !passes_join(w.out, &w.t.values, word, 0) {
        return word;
    }
    let join = Join {
        a: word,
        b: imm(0),
        width: narrowest(!w.t.values.known_of(word).zeros),
        order: Order::Same,
        stops: false,
    };
    match join.value(w, dest) {
        Some(value) => value,
        None => word,
    }
}

pub fn zext(w: &mut Walk, dest: Dest, from: Width, src: Operand) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) src }
    ensures { Valued w.old w.new dest (Holding src) (word_of (Zx (width_bits from) src)) result }
{
    if !is_field(w.out, &w.t.values, src, 0, word::bytes(from)) {
        return arith::zext(w, dest, from, src);
    }
    let plain = arith::zext(w, Dest::Fresh, from, src);
    field(w, dest, plain)
}

/// The bytes of its operand that an operation takes out.
#[derive(Clone, Copy)]
struct Part {
    from: u32,
    len: u32,
}

fn part_of(op: BinOp, s: Size, by: Operand) -> Option<Part> {
    let Operand::Imm { bits } = by else {
        return None;
    };
    let all = word::bytes(word::width_of(s));
    if op == BinOp::Shr && bits % 8 == 0 && bits / 8 < all as u64 {
        let from = (bits / 8) as u32;
        let len = all - from;
        return Some(Part { from, len });
    }
    match (op, bits) {
        (BinOp::And, 0xff) => Some(Part { from: 0, len: 1 }),
        (BinOp::And, 0xffff) => Some(Part { from: 0, len: 2 }),
        (BinOp::And, 0xffff_ffff) => Some(Part { from: 0, len: 4 }),
        _ => None,
    }
}

pub fn bin(w: &mut Walk, dst: Reg, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) (Dest.Reg dst)
        × Live (out_of w.old) a
        × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ a b) (word_of (On s op a b)) result }
{
    let Some(part) = part_of(op, s, b) else {
        return chains::bin(w, dst, op, s, a, b);
    };
    if !is_field(w.out, &w.t.values, a, part.from, part.len) {
        return chains::bin(w, dst, op, s, a, b);
    }
    let plain = arith::bin(w, Dest::Fresh, op, s, a, b);
    field(w, Dest::Reg { reg: dst }, plain)
}
