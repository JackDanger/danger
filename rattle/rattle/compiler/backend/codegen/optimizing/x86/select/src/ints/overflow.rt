// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test that a signed sum, difference or product fits, as the overflow flag of that operation.

ghost { from Rattle.mid.specs.Meaning use test };
ghost { from Rattle.mid.types use Cond as MidCond, Inst as MidInst, Operand };
ghost { from Rattle.select_base.specs.Views use OperandOk, RegOk, TestOk };
ghost { from Rattle.selected.specs.Lemmas.Overflows use top };
ghost { from Rattle.x64_select.specs.At use Did, LineSelected, Ready as Ready_ };
ghost {
  from Rattle.x64_select.specs.Overflows use
    Chose, Done, Doubled, Found, LessIs, Multiplies, Negates, OverOk, Renewed, Says, Sets, Signed,
    Steps, Sums, Tells, Turned, apart, asks, differs, kept, when_is, word
};
ghost { from Rattle.x64_select.types use ints-overflow-Kind as Kind };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.Carry use pick };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::cx::Cx;
use crate::ints::arith;
use crate::made::{Flag, Made};
use crate::{cx, made, operand};
use machine::{Size, Width};
use mid::{BinOp, Operand, Reg, Test};
use mid_func::operand::{imm, is_imm, same, same_pair};
use select_base::live;
use support::word;
use x64::{AluOp, Cond, Op};
use x64_support::negated;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Sum,
    Difference,
    Product,
}

/// `to` holds the operation of `lhs` and `rhs`, which the rows from `at` to `beside` read. The test
/// holds where it overflows, or without `wraps` where it does not.
#[derive(Clone, Copy)]
pub struct Over {
    pub kind: Kind,
    pub s: Size,
    pub to: Reg,
    pub lhs: Operand,
    pub rhs: Operand,
    pub at: u32,
    pub beside: u32,
    pub wraps: bool,
    /// The line that wrote `to` is faster than the operation, so it stays.
    pub stays: bool,
}

/// `low` is below `high`, as signed numbers, or without `holds` it is not.
#[derive(Clone, Copy)]
pub struct Less {
    pub low: Operand,
    pub high: Operand,
    pub holds: bool,
}

fn less_of(cond: mid::Cond, lhs: Operand, rhs: Operand) -> Option<Less>
    ensures { LessIs cond lhs rhs result }
{
    let (low, high, holds) = match cond {
        mid::Cond::Slt => (lhs, rhs, true),
        mid::Cond::Sge => (lhs, rhs, false),
        mid::Cond::Sgt => (rhs, lhs, true),
        mid::Cond::Sle => (rhs, lhs, false),
        _ => return None,
    };
    Some(Less { low, high, holds })
}

/// A sum that fits is below one term just where the other is negative.
fn of_sum(cx: &mut Cx, order: Flag, sign: Flag) -> Option<Over>
    requires { Ready_ cx.old × Signed cx.old order sign }
    ensures { Did cx.old cx.new [] × Says cx.old (apart order.w order sign) result }
{
    let Operand::Reg { reg: to } = order.lhs else {
        return None;
    };
    let sum = made::by_any_bin(cx, order.lhs)?;
    if sum.op != BinOp::Add || word::width_of(sum.s) != order.w {
        return None;
    }
    if !same_pair(sum.lhs, sum.rhs, order.rhs, sign.lhs) {
        return None;
    }
    Some(Over {
        kind: Kind::Sum,
        s: sum.s,
        to,
        lhs: order.rhs,
        rhs: sign.lhs,
        at: sum.at,
        beside: sign.at,
        wraps: true,
        stays: false,
    })
}

/// A difference that fits is above its first term just where the second is negative.
fn of_difference(cx: &mut Cx, order: Flag, sign: Flag) -> Option<Over>
    requires { Ready_ cx.old × Signed cx.old order sign }
    ensures { Did cx.old cx.new [] × Says cx.old (apart order.w order sign) result }
{
    let Operand::Reg { reg: to } = order.rhs else {
        return None;
    };
    let rest = made::by_any_bin(cx, order.rhs)?;
    if rest.op != BinOp::Sub || word::width_of(rest.s) != order.w {
        return None;
    }
    if !same(rest.lhs, order.lhs) || !same(rest.rhs, sign.lhs) {
        return None;
    }
    Some(Over {
        kind: Kind::Difference,
        s: rest.s,
        to,
        lhs: rest.lhs,
        rhs: rest.rhs,
        at: rest.at,
        beside: sign.at,
        wraps: true,
        stays: false,
    })
}

/// The operation that overflows just where the two flags differ.
fn of_flags(cx: &mut Cx, order: Flag, sign: Flag) -> Option<Over>
    requires { Ready_ cx.old × Signed cx.old order sign }
    ensures { Did cx.old cx.new [] × Says cx.old (differs order sign) result }
{
    if order.cond != mid::Cond::Sgt {
        return of_less(cx, order, sign);
    }
    let turned = Flag {
        cond: mid::Cond::Slt,
        lhs: order.rhs,
        rhs: order.lhs,
        ..order
    };
    of_less(cx, turned, sign)
}

fn of_less(cx: &mut Cx, order: Flag, sign: Flag) -> Option<Over>
    requires { Ready_ cx.old × Signed cx.old order sign }
    ensures { Did cx.old cx.new [] × Says cx.old (differs order sign) result }
{
    if order.cond != mid::Cond::Slt || sign.cond != mid::Cond::Slt {
        return None;
    }
    if order.w != sign.w || !same(sign.rhs, imm(0)) {
        return None;
    }
    match of_sum(cx, order, sign) {
        Some(found) => Some(found),
        None => of_difference(cx, order, sign),
    }
}

fn top(s: Size) -> u64
    ensures { result ≡ top s }
{
    match s {
        Size::S32 => 31,
        Size::S64 => 63,
    }
}

/// Whether `lower` is the product of the operands of `upper`, or the shift that gives it.
fn multiplies(lower: Made, upper: Made) -> bool
    ensures { T result → Multiplies lower upper }
{
    if lower.s != upper.s || !same(lower.lhs, upper.lhs) {
        return false;
    }
    if lower.op == BinOp::Mul {
        return same(lower.rhs, upper.rhs);
    }
    let Operand::Imm { bits } = lower.rhs else {
        return false;
    };
    if lower.op != BinOp::Shl || bits >= top(lower.s) {
        return false;
    }
    same(upper.rhs, imm(1 << bits))
}

/// The product whose upper half is `high`, and the sign of whose lower half is `sign`.
fn of_product(cx: &mut Cx, w: Width, high: Operand, sign: Operand) -> Option<Over>
    requires { Ready_ cx.old × OperandOk cx.old high × OperandOk cx.old sign }
    ensures { Did cx.old cx.new [] × Says cx.old (asks MidCond.Ne w high sign) result }
{
    let upper = made::by_any_bin(cx, high)?;
    if upper.op != BinOp::MulHighSigned || word::width_of(upper.s) != w {
        return None;
    }
    let spread = made::by_any_bin(cx, sign)?;
    if spread.op != BinOp::Sar || spread.s != upper.s || !same(spread.rhs, imm(top(upper.s))) {
        return None;
    }
    let Operand::Reg { reg: to } = spread.lhs else {
        return None;
    };
    let lower = made::by_any_bin(cx, spread.lhs)?;
    if !multiplies(lower, upper) {
        return None;
    }
    // A word that was just loaded waits for no earlier turn of a loop.
    let is_loaded = made::follows_load(cx.f, cx.first, cx.at, upper.lhs);
    let found = Over {
        kind: Kind::Product,
        s: upper.s,
        to,
        lhs: upper.lhs,
        rhs: upper.rhs,
        at: lower.at,
        beside: upper.at,
        wraps: true,
        stays: lower.op == BinOp::Shl && !is_loaded,
    };
    Some(found.doubled())
}

/// The operation that overflows just where the two words differ.
fn of_apart(cx: &mut Cx, w: Width, lhs: Operand, rhs: Operand) -> Option<Over>
    requires { Ready_ cx.old × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures { Did cx.old cx.new [] × Says cx.old (asks MidCond.Ne w lhs rhs) result }
{
    let Some(first) = made::by_set(cx, lhs) else {
        return of_product(cx, w, lhs, rhs);
    };
    let second = made::by_set(cx, rhs)?;
    match of_flags(cx, first, second) {
        Some(found) => Some(found),
        None => of_flags(cx, second, first),
    }
}

/// `sum` is `from` plus a number other than 0. The answer's test is that `sum` is below `from`.
fn of_step(cx: &mut Cx, w: Width, sum: Operand, from: Operand) -> Option<Over>
    requires { Ready_ cx.old × OperandOk cx.old sum × OperandOk cx.old from }
    ensures { Did cx.old cx.new [] × Steps cx.old w sum from result }
{
    let Operand::Reg { reg: to } = sum else {
        return None;
    };
    let made = made::by_any_bin(cx, sum)?;
    let Operand::Imm { bits } = made.rhs else {
        return None;
    };
    if made.op != BinOp::Add || word::width_of(made.s) != w || !same(made.lhs, from) {
        return None;
    }
    let by = word::low(w, bits);
    if by == 0 {
        return None;
    }
    Some(Over {
        kind: Kind::Sum,
        s: made.s,
        to,
        lhs: from,
        rhs: made.rhs,
        at: made.at,
        beside: made.at,
        wraps: by <= word::mask(w) / 2,
        stays: false,
    })
}

impl Over {
    /// A product by 2 is a sum.
    fn doubled(self) -> Over
        requires { self.kind ≡ Kind.Product }
        ensures { Doubled self result }
    {
        if !same(self.rhs, imm(2)) {
            return self;
        }
        Over {
            kind: Kind::Sum,
            rhs: self.lhs,
            stays: false,
            ..self
        }
    }

    /// The same operation, for the same test or without `same` its opposite.
    fn kept(self, same: bool) -> Over
        ensures { result ≡ kept self same }
    {
        Over {
            wraps: self.wraps == same,
            ..self
        }
    }
}

fn of_order(cx: &mut Cx, w: Width, less: Less) -> Option<Over>
    requires { Ready_ cx.old × OperandOk cx.old less.low × OperandOk cx.old less.high }
    ensures {
        Did cx.old cx.new []
        × Says cx.old (λ ρ. pick less.holds (asks MidCond.Slt w less.low less.high ρ)) result
    }
{
    if let Some(found) = of_step(cx, w, less.low, less.high) {
        return Some(found.kept(less.holds));
    }
    let found = of_step(cx, w, less.high, less.low)?;
    Some(found.kept(!less.holds))
}

/// The operation whose overflow the test asks for.
pub fn of_test(cx: &mut Cx, asked: Test) -> Option<Over>
    requires { Ready_ cx.old × TestOk cx.old asked }
    ensures { Did cx.old cx.new [] × Says cx.old (λ ρ. test ρ asked) result }
{
    let Test::Int { cond, w, lhs, rhs } = asked else {
        return None;
    };
    if is_imm(rhs) {
        return None;
    }
    if !made::follows_flag(cx.f, cx.first, cx.at)
        && !made::follows_step(cx.f, cx.first, cx.at, lhs, rhs)
    {
        return None;
    }
    match cond {
        mid::Cond::Ne => of_apart(cx, w, lhs, rhs),
        mid::Cond::Eq => {
            let found = of_apart(cx, w, lhs, rhs)?;
            Some(found.kept(false))
        }
        _ => {
            let less = less_of(cond, lhs, rhs)?;
            of_order(cx, w, less)
        }
    }
}

/// Whether to swap the operands: the instruction overwrites the first and may read the second from
/// memory. Outside a loop it overwrites the newer register, which is less likely to be spilled
/// across a call.
fn turns(cx: &mut Cx, o: Over, a: Reg, b: Reg) -> bool
    requires { Ready_ cx.old × OverOk cx.old o × RegOk cx.old a × RegOk cx.old b }
    ensures { Did cx.old cx.new [] }
{
    if !cx.s.dies(cx.block, b) {
        return false;
    }
    if !cx.s.dies(cx.block, a) {
        return true;
    }
    let w = word::width_of(o.s);
    if operand::folds_among(cx, w, o.rhs, o.at, o.beside) {
        return false;
    }
    if cx.depth == 0 && a.id < b.id {
        return true;
    }
    operand::folds_among(cx, w, o.lhs, o.at, o.beside)
}

/// The same operation, with its operands in the cheaper order.
fn in_order(cx: &mut Cx, o: Over) -> Over
    requires { Ready_ cx.old × OverOk cx.old o }
    ensures { Did cx.old cx.new [] × Turned cx.old o result }
{
    let (Operand::Reg { reg: a }, Operand::Reg { reg: b }) = (o.lhs, o.rhs) else {
        return o;
    };
    if let Kind::Difference = o.kind {
        return o;
    }
    if !turns(cx, o, a, b) {
        return o;
    }
    Over {
        lhs: o.rhs,
        rhs: o.lhs,
        ..o
    }
}

fn summed(cx: &mut Cx, op: AluOp, o: Over) -> machine::Reg
    requires { Ready_ cx.old × OverOk cx.old o × Sums op o.kind }
    ensures { Done cx.old cx.new result (word o) (Sets o) }
{
    let w = word::width_of(o.s);
    if let Some(imm) = cx::immediate(w, o.rhs) {
        let acc = cx.fresh();
        cx::materialize(cx, acc, o.lhs);
        let dst = cx::rm(acc);
        cx.op(Op::AluImm { op, dst, imm });
        return acc;
    }
    let src = operand::rm_among(cx, w, o.rhs, o.at, o.beside);
    let dst = cx.fresh();
    cx::materialize(cx, dst, o.lhs);
    cx.op(Op::Alu { op, w, dst, src });
    dst
}

fn multiplied(cx: &mut Cx, o: Over) -> machine::Reg
    requires { Ready_ cx.old × OverOk cx.old o × (o.kind ≡ Kind.Product) }
    ensures { Done cx.old cx.new result (word o) (Sets o) }
{
    let s = o.s;
    let w = word::width_of(s);
    if let Operand::Imm { bits } = o.rhs {
        if cx::fits_imm32(s, bits) {
            let src = operand::rm_among(cx, w, o.lhs, o.at, o.beside);
            let dst = cx.fresh();
            let imm = word::low_i32(bits);
            cx.op(Op::ImulImm { s, dst, src, imm });
            return dst;
        }
    }
    let src = operand::rm_among(cx, w, o.rhs, o.at, o.beside);
    let dst = cx.fresh();
    cx::materialize(cx, dst, o.lhs);
    cx.op(Op::Imul { s, dst, src });
    dst
}

/// Does the operation again, into a new register.
pub fn redo(cx: &mut Cx, found: Over) -> machine::Reg
    requires { Ready_ cx.old × OverOk cx.old found }
    ensures { Done cx.old cx.new result (word found) (Tells found) }
{
    let o = in_order(cx, found);
    match o.kind {
        Kind::Sum => summed(cx, AluOp::Add, o),
        Kind::Difference => summed(cx, AluOp::Sub, o),
        Kind::Product => multiplied(cx, o),
    }
}

/// The condition under which the test holds.
pub fn when(o: Over) -> Cond
    ensures { result ≡ when_is o }
{
    if o.wraps { Cond::O } else { Cond::No }
}

/// The code of a branch does the operation in the place of the line above it, which is dropped
/// unless another line reads it.
pub fn renew(cx: &mut Cx, o: Over)
    requires { Ready_ cx.old × OverOk cx.old o × RegOk cx.old o.to }
    ensures { Renewed cx.old cx.new o }
{
    live::take_over(cx, o.to);
    let acc = redo(cx, o);
    arith::finish(cx, o.to, acc);
}

/// `dst` becomes `other` under the condition, and goes to `to`.
fn choose(cx: &mut Cx, cond: Cond, dst: machine::Reg, other: Operand, to: Reg)
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old other }
    ensures { Chose cx.old cx.new cond dst other to }
{
    let src = cx::rm(cx::in_gpr(cx, other));
    let s = Size::S64;
    cx.op(Op::Cmov { cond, s, dst, src });
    cx::move_result(cx, to, dst);
}

/// A select that takes the operation's own word where the test holds.
pub fn select_yes(cx: &mut Cx, asked: Test, o: Over, to: Reg, no: Operand)
    requires {
        Ready_ cx.old × Found cx.old (λ ρ. test ρ asked) o × RegOk cx.old to × OperandOk cx.old no
    }
    ensures { LineSelected cx.old cx.new (MidInst.Select asked to (Operand.Reg o.to) no) }
{
    let dst = redo(cx, o);
    choose(cx, negated(when(o)), dst, no, to);
}

/// The same, where it fails.
pub fn select_no(cx: &mut Cx, asked: Test, o: Over, to: Reg, yes: Operand)
    requires {
        Ready_ cx.old × Found cx.old (λ ρ. test ρ asked) o × RegOk cx.old to × OperandOk cx.old yes
    }
    ensures { LineSelected cx.old cx.new (MidInst.Select asked to yes (Operand.Reg o.to)) }
{
    let dst = redo(cx, o);
    choose(cx, when(o), dst, yes, to);
}

/// The negation of `x`, where the select takes it just where `x` is negative.
pub fn negation(cx: &mut Cx, asked: Test, yes: Operand) -> Option<Over>
    requires { Ready_ cx.old × TestOk cx.old asked × OperandOk cx.old yes }
    ensures { Did cx.old cx.new [] × Negates cx.old asked yes result }
{
    let Test::Int {
        cond: mid::Cond::Slt,
        w,
        lhs,
        rhs: Operand::Imm { bits: 0 },
    } = asked
    else {
        return None;
    };
    let Operand::Reg { reg: to } = yes else {
        return None;
    };
    let at = cx.at;
    let made = made::by_bin(cx, yes, at)?;
    if made.op != BinOp::Sub || word::width_of(made.s) != w {
        return None;
    }
    if !same(made.lhs, imm(0)) || !same(made.rhs, lhs) {
        return None;
    }
    Some(Over {
        kind: Kind::Difference,
        s: made.s,
        to,
        lhs: made.lhs,
        rhs: lhs,
        at,
        beside: at,
        wraps: true,
        stays: false,
    })
}

/// The flags of `0 - x` say whether `x` is negative.
pub fn magnitude(cx: &mut Cx, asked: Test, o: Over, to: Reg, yes: Operand, no: Operand)
    requires {
        Ready_ cx.old
        × Negates cx.old asked yes (Option.some o)
        × RegOk cx.old to
        × OperandOk cx.old no
    }
    ensures { LineSelected cx.old cx.new (MidInst.Select asked to yes no) }
{
    let dst = summed(cx, AluOp::Sub, o);
    choose(cx, Cond::Le, dst, no, to);
}
