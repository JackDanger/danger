//===- AggressiveInstCombine.cpp ------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Products written in halves of 32 bits, as one multiplication.

ghost { from Rattle.mid.types use BinOp };
ghost {
  from Rattle.simplify.specs.Rules.Products use
    Cofactor, CrossedAt, CrossedOver, Joined as Joined_, Ladder, LowHalf, Operands, Product,
    Shifted as Shifted_
};
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };

use crate::walk::tables::values::{Values, def, resolved};
use machine::{Size, Width};
use mid::{BinOp, Func, Inst, Operand};
use mid_func::operand::{imm, reg, same};

/// Two operands, or none where the instruction is of another form.
#[derive(Clone, Copy)]
pub enum Pair {
    Of { x: Operand, y: Operand },
    None,
}

/// The operands of the 64-bit operation `op` that wrote `operand`.
pub fn operands(out: &Func, v: &Values, op: BinOp, operand: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now operand }
    ensures { Operands out.now v.now op operand result }
{
    match def(out, v, operand) {
        Inst::Bin {
            op: found,
            s: Size::S64,
            lhs,
            rhs,
            ..
        } if found == op => Pair::Of {
            x: resolved(out, v, lhs),
            y: resolved(out, v, rhs),
        },
        _ => Pair::None,
    }
}

/// What `op` shifted by 32 to give `operand`.
pub fn shifted(out: &Func, v: &Values, op: BinOp, operand: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now operand }
    ensures { Shifted_ out.now v.now op operand result }
{
    match operands(out, v, op, operand) {
        Pair::Of { x, y } if same(y, imm(32)) => Some(x),
        _ => None,
    }
}

fn is_low_half(out: &Func, v: &Values, low: Operand, word: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now low }
    ensures { result ≡ true → LowHalf out.now v.now low word }
{
    match def(out, v, low) {
        Inst::Zext {
            from: Width::W32,
            src,
            ..
        } => same(reg(src), word),
        _ => false,
    }
}

/// The word whose halves these are.
fn joined(out: &Func, v: &Values, high: Operand, low: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now high × Live out.now low }
    ensures { Joined_ out.now v.now high low result }
{
    if let Operand::Imm { bits: h } = high {
        if let Operand::Imm { bits: l } = low {
            if h <= 0xffff_ffff && l <= 0xffff_ffff {
                return Some(imm(h << 32 | l));
            }
        }
        return None;
    }
    match shifted(out, v, BinOp::Shr, high) {
        Some(word) if is_low_half(out, v, low, word) => Some(word),
        _ => None,
    }
}

/// The other factor of `product`, one of whose factors is `factor`.
fn cofactor(out: &Func, v: &Values, product: Operand, factor: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now product }
    ensures { Cofactor out.now v.now product factor result }
{
    let Pair::Of { x, y } = operands(out, v, BinOp::Mul, product) else {
        return None;
    };
    if same(y, factor) {
        return Some(x);
    }
    if same(x, factor) {
        return Some(y);
    }
    None
}

/// The words `a` and `b`, and their high halves.
#[derive(Drop)]
enum Crossed {
    By {
        a1: Operand,
        b1: Operand,
        a: Operand,
        b: Operand,
    },
    None,
}

/// The words a and b with these low halves, where `p` is a1 * b0 and `q` is a0 * b1.
fn halves_of(out: &Func, v: &Values, a0: Operand, b0: Operand, p: Operand, q: Operand) -> Crossed
    requires {
        Readable_ out.now v.now × Live out.now a0 × Live out.now b0 × Live out.now p × Live out.now q
    }
    ensures { CrossedAt out.now v.now a0 b0 p q result }
{
    let Some(a1) = cofactor(out, v, p, b0) else {
        return Crossed::None;
    };
    let Some(b1) = cofactor(out, v, q, a0) else {
        return Crossed::None;
    };
    let Some(a) = joined(out, v, a1, a0) else {
        return Crossed::None;
    };
    let Some(b) = joined(out, v, b1, b0) else {
        return Crossed::None;
    };
    Crossed::By { a1, b1, a, b }
}

/// As `halves_of`, for the factors of `low` in either order.
fn crossed_over(out: &Func, v: &Values, low: Operand, p: Operand, q: Operand) -> Crossed
    requires { Readable_ out.now v.now × Live out.now low × Live out.now p × Live out.now q }
    ensures { CrossedOver out.now v.now low p q result }
{
    let Pair::Of { x, y } = operands(out, v, BinOp::Mul, low) else {
        return Crossed::None;
    };
    match halves_of(out, v, x, y, p, q) {
        Crossed::None => halves_of(out, v, y, x, p, q),
        found => found,
    }
}

/// The words whose product, modulo 2^64, is `low + moved`: a0 * b0 + ((a1 * b0 + a0 * b1) << 32).
fn low_product(out: &Func, v: &Values, low: Operand, moved: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now low × Live out.now moved }
    ensures { Product BinOp.Mul out.now v.now low moved result }
{
    let Some(mixed) = shifted(out, v, BinOp::Shl, moved) else {
        return Pair::None;
    };
    let Pair::Of { x: p, y: q } = operands(out, v, BinOp::Add, mixed) else {
        return Pair::None;
    };
    match crossed_over(out, v, low, p, q) {
        Crossed::By { a, b, .. } => Pair::Of { x: a, y: b },
        Crossed::None => Pair::None,
    }
}

/// The words whose product is `x + y`.
pub fn product(out: &Func, v: &Values, x: Operand, y: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now x × Live out.now y }
    ensures { Product BinOp.Mul out.now v.now x y result }
{
    match low_product(out, v, x, y) {
        Pair::None => low_product(out, v, y, x),
        found => found,
    }
}

/// `sum` as two terms, with the product first where there is one.
fn product_first(out: &Func, v: &Values, sum: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now sum }
    ensures { Operands out.now v.now BinOp.Add sum result }
{
    let Pair::Of { x, y } = operands(out, v, BinOp::Add, sum) else {
        return Pair::None;
    };
    match operands(out, v, BinOp::Mul, x) {
        Pair::Of { .. } => Pair::Of { x, y },
        Pair::None => Pair::Of { x: y, y: x },
    }
}

/// The words whose product's upper half is `high + (t >> 32) + (u >> 32)`, where `high` is
/// a1 * b1, `t` is a1 * b0 + (a0 * b0 >> 32), and `u` is a0 * b1 plus the low half of `t`.
fn ladder(out: &Func, v: &Values, high: Operand, t: Operand, u: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now high × Live out.now t × Live out.now u }
    ensures { Ladder out.now v.now high t u result }
{
    let Pair::Of { x: p, y: carry } = product_first(out, v, t) else {
        return Pair::None;
    };
    let Pair::Of { x: q, y: kept } = product_first(out, v, u) else {
        return Pair::None;
    };
    let Some(low) = shifted(out, v, BinOp::Shr, carry) else {
        return Pair::None;
    };
    let Crossed::By { a1, b1, a, b } = crossed_over(out, v, low, p, q) else {
        return Pair::None;
    };
    match cofactor(out, v, high, a1) {
        Some(word) if same(word, b1) && is_low_half(out, v, kept, t) => Pair::Of { x: a, y: b },
        _ => Pair::None,
    }
}

fn high_of_sum(out: &Func, v: &Values, sum: Operand, last: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now sum × Live out.now last }
    ensures { Product BinOp.MulHigh out.now v.now sum last result }
{
    let Some(u) = shifted(out, v, BinOp::Shr, last) else {
        return Pair::None;
    };
    let Pair::Of { x: high, y: first } = product_first(out, v, sum) else {
        return Pair::None;
    };
    let Some(t) = shifted(out, v, BinOp::Shr, first) else {
        return Pair::None;
    };
    match ladder(out, v, high, t, u) {
        Pair::None => ladder(out, v, high, u, t),
        found => found,
    }
}

/// The words whose product's upper half is `x + y`.
pub fn high_product(out: &Func, v: &Values, x: Operand, y: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now x × Live out.now y }
    ensures { Product BinOp.MulHigh out.now v.now x y result }
{
    match high_of_sum(out, v, x, y) {
        Pair::None => high_of_sum(out, v, y, x),
        found => found,
    }
}
