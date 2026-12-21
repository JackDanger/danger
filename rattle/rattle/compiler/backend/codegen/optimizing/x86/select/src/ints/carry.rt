// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A flag that is added or subtracted, as the carry of `adc` or `sbb`.

ghost { from Rattle.machine.specs.Sizes use size };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Meaning use Regs as MidRegs, operand, test as test_of };
ghost {
  from Rattle.mid.types use BinOp, Cond as MidCond, Inst as MidInst, Test-Type as Test, ThreeOp
};
ghost { from Rattle.select_base.specs.Views use OperandOk, ReadOk, RegOk, past_of };
ghost { from Rattle.select_base.specs.Words use CarriesBoth };
ghost { from Rattle.selected.specs.Lemmas.Lines use Value };
ghost { from Rattle.selected.specs.Lemmas.Values use bin_of, three_of };
ghost { from Rattle.wide_run.specs.Run use Mem };
ghost { from Rattle.x64.specs.Values use alu_val };
ghost { from Rattle.x64.types use AluOp as XAlu, Cond as XCond };
ghost { from Rattle.x64_select.specs.At use Cx, Did, LineSelected, Ready as Ready_ };
ghost {
  from Rattle.x64_select.specs.Views use
    AsFlagged, BelowFor, BorrowFor, ForLines, OneBit, SameCarry, Stepped, Takes, flag_test, low_bit
};
ghost { from Rattle.x64_select_theory.specs.At use Past };
ghost { from Rattle.x64_select_theory.specs.Chip use chip };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.Carry use Counts };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.Carry.Chains use chain_carry, chain_of };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use of_bool as bool_byte };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::cx::Cx;
use crate::ints::{arith, one_bit};
use crate::made::{Flag, Made};
use crate::{choose, compare, cx, made, operand};
use machine::{Size, Width};
use mid::{BinOp, Cond, Operand, Reg};
use mid_func::operand::{imm, is_imm, same};
use support::word;
use x64::AluOp;

/// The flag is `a < b` where `below` is true, and its opposite where it is false.
#[derive(Clone, Copy)]
pub struct Borrow {
    pub below: bool,
    pub a: Operand,
    pub b: Operand,
}

/// `a <= b` is `!(b < a)`, and `a <= n` is `a < n + 1`.
fn under_next(below: bool, flag: Flag) -> Option<Borrow>
    ensures {
        BorrowFor flag (λ ρ. test_of ρ (Test.Int MidCond.Ule flag.w flag.lhs flag.rhs)) below result
    }
{
    match flag.rhs {
        Operand::Reg { .. } => Some(Borrow {
            below: !below,
            a: flag.rhs,
            b: flag.lhs,
        }),
        Operand::Imm { bits } => {
            let n = word::low(flag.w, bits);
            if n == word::mask(flag.w) {
                return None;
            }
            Some(Borrow {
                below,
                a: flag.lhs,
                b: imm(n + 1),
            })
        }
    }
}

fn at_zero(below: bool, flag: Flag) -> Option<Borrow>
    ensures {
        BorrowFor flag (λ ρ. test_of ρ (Test.Int MidCond.Eq flag.w flag.lhs flag.rhs)) below result
    }
{
    match flag.rhs {
        Operand::Imm { bits: 0 } => under_next(below, flag),
        _ => None,
    }
}

pub fn borrow_of(flag: Flag) -> Option<Borrow>
    ensures { BorrowFor flag (λ ρ. test_of ρ (flag_test flag)) true result }
{
    let (a, b) = (flag.lhs, flag.rhs);
    match flag.cond {
        Cond::Ult => Some(Borrow { below: true, a, b }),
        Cond::Uge => Some(Borrow { below: false, a, b }),
        Cond::Ule => under_next(true, flag),
        Cond::Ugt => under_next(false, flag),
        Cond::Eq => at_zero(true, flag),
        Cond::Ne => at_zero(false, flag),
        Cond::Slt | Cond::Sle | Cond::Sgt | Cond::Sge => None,
    }
}

/// `lhs op rhs`, with the carry.
#[derive(Clone, Copy)]
struct Carried {
    op: AluOp,
    lhs: Operand,
    rhs: Operand,
}

/// Whether the operand is a flag that `absorb` can use, set on the line before the one at `at`.
fn is_fresh_carry(cx: &mut Cx, flag: Operand, at: u32) -> bool
    requires { Ready_ cx.old × OperandOk cx.old flag }
    ensures { Did cx.old cx.new [] }
{
    let Some(set) = made::by_set_for(cx, flag, at) else {
        return false;
    };
    if let None = borrow_of(set) {
        return false;
    }
    set.at >= at.saturating_sub(1)
}

/// Whether `x` is an add of a flag set on the line before, which becomes an `adc` itself, so the
/// caller leaves it and adds its own carry to `x`.
fn takes_carry(cx: &mut Cx, made: Made) -> bool
    requires { Ready_ cx.old × OperandOk cx.old made.lhs × OperandOk cx.old made.rhs }
    ensures { Did cx.old cx.new [] }
{
    if made.op != BinOp::Add {
        return false;
    }
    if is_fresh_carry(cx, made.rhs, made.at) {
        return true;
    }
    is_fresh_carry(cx, made.lhs, made.at)
}

/// The operation that gives `x` plus or minus CF. If an operation of the same kind made `x`, this
/// one takes its operands, unless that one takes a carry itself.
fn with_carry(cx: &mut Cx, kind: BinOp, s: Size, x: Operand) -> Carried
    requires { Ready_ cx.old × OperandOk cx.old x × Counts kind }
    ensures { Did cx.old cx.new [] × Takes cx.new kind s x true result }
{
    let op = if kind == BinOp::Add {
        AluOp::Adc
    } else {
        AluOp::Sbb
    };
    let at = cx.at;
    match made::by_bin(cx, x, at) {
        Some(made) if made.op == kind && made.s == s => {
            if takes_carry(cx, made) {
                Carried {
                    op,
                    lhs: x,
                    rhs: imm(0),
                }
            } else {
                Carried {
                    op,
                    lhs: made.lhs,
                    rhs: made.rhs,
                }
            }
        }
        _ => Carried {
            op,
            lhs: x,
            rhs: imm(0),
        },
    }
}

/// The same, where the flag is 1 less CF: `x + 1 - c` by `sbb` of -1, and `x - 1 + c` by `adc` of
/// -1.
fn against_carry(kind: BinOp, x: Operand) -> Carried
    requires { Counts kind }
    ensures { (c : Cx) (s : Size) → OperandOk c x → Takes c kind s x false result }
{
    Carried {
        op: if kind == BinOp::Add {
            AluOp::Sbb
        } else {
            AluOp::Adc
        },
        lhs: x,
        rhs: imm(u64::MAX),
    }
}

/// Emits `x + flag` or `x - flag`, as `kind` says, if a comparison can leave the flag in CF.
/// Returns whether it did.
fn after_compare(cx: &mut Cx, kind: BinOp, s: Size, to: Reg, x: Operand, flag: Operand) -> bool
    requires {
        Ready_ cx.old × RegOk cx.old to × OperandOk cx.old x × OperandOk cx.old flag × Counts kind
    }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of kind s x flag))
    }
{
    let Some(set) = made::by_set(cx, flag) else {
        return false;
    };
    let Some(borrow) = borrow_of(set) else {
        return false;
    };
    let sum = if borrow.below {
        with_carry(cx, kind, s, x)
    } else {
        against_carry(kind, x)
    };
    compare::in_order(cx, Cond::Ult, set.w, borrow.a, borrow.b, set.at);
    let acc = cx.fresh();
    cx::materialize(cx, acc, sum.lhs);
    operand::apply(cx, sum.op, word::width_of(s), cx::rm(acc), sum.rhs);
    arith::finish(cx, to, acc);
    true
}

/// A comparison of `a < b` that says the flag.
#[derive(Clone, Copy)]
pub struct Below {
    pub w: Width,
    pub a: Operand,
    pub b: Operand,
    pub at: u32,
}

/// A sum carries against either term, so compare with the term that a product just made, and let
/// the sum overwrite the other.
fn newer_term(cx: &mut Cx, w: Width, sum: Operand, term: Operand) -> Operand
    requires { Ready_ cx.old × OperandOk cx.old sum × OperandOk cx.old term }
    ensures { Did cx.old cx.new [] × SameCarry cx.old w sum term result }
{
    let Some(made) = made::by_any_bin(cx, sum) else {
        return term;
    };
    if made.op != BinOp::Add || word::width_of(made.s) != w {
        return term;
    }
    let other = if same(made.lhs, term) {
        made.rhs
    } else if same(made.rhs, term) {
        made.lhs
    } else {
        return term;
    };
    match made::by_any_bin(cx, other) {
        Some(product) if product.op == BinOp::Mul => other,
        _ => term,
    }
}

/// The comparison that set the flag, if one did and CF can say it.
fn below_of(cx: &mut Cx, flag: Operand, reader: u32) -> Option<Below>
    requires { Ready_ cx.old × OperandOk cx.old flag }
    ensures { Did cx.old cx.new [] × BelowFor cx.old flag result }
{
    let set = made::by_set_for(cx, flag, reader)?;
    let borrow = borrow_of(set)?;
    if borrow.below {
        let b = newer_term(cx, set.w, borrow.a, borrow.b);
        Some(Below {
            w: set.w,
            a: borrow.a,
            b,
            at: set.at,
        })
    } else {
        None
    }
}

/// Leaves the low bit of the flag in CF, by the comparison that made it if one did.
pub fn raise(cx: &mut Cx, flag: Operand)
    requires { Ready_ cx.old × OperandOk cx.old flag }
    ensures { AsFlagged cx.old cx.new (low_bit flag) XCond.B }
{
    let at = cx.at;
    raise_for(cx, flag, at);
}

/// The same, where the instruction at `reader` reads the flag.
fn raise_for(cx: &mut Cx, flag: Operand, reader: u32)
    requires { Ready_ cx.old × OperandOk cx.old flag }
    ensures { AsFlagged cx.old cx.new (low_bit flag) XCond.B }
{
    match below_of(cx, flag, reader) {
        Some(set) => {
            compare::in_order(cx, Cond::Ult, set.w, set.a, set.b, set.at);
        }
        None => one_bit::test_bit(cx, Size::S32, flag, imm(0)),
    }
}

/// The operation of a step of a carry chain.
fn chain_op(less: bool) -> AluOp
    ensures { result ≡ chain_of less }
{
    if less { AluOp::Sbb } else { AluOp::Adc }
}

/// A step of a carry chain, which leaves the word in a new register and the carry in CF.
fn step(cx: &mut Cx, less: bool, a: Reg, b: Reg, c: Reg) -> machine::Reg
    requires { Ready_ cx.old × ReadOk cx.old a × ReadOk cx.old b × ReadOk cx.old c }
    ensures {
        Stepped cx.old cx.new result
          (three_of (ThreeOp.Sum less) a b c)
          (λ ρ. chain_carry less (ρ a.id) (ρ b.id) (ρ c.id))
    }
{
    raise(cx, Operand::Reg { reg: c });
    let acc = cx.fresh();
    cx::materialize(cx, acc, Operand::Reg { reg: a });
    let op = chain_op(less);
    operand::apply(cx, op, Width::W64, cx::rm(acc), Operand::Reg { reg: b });
    acc
}

/// One step of a carry chain, of which only the word is read.
pub fn sum(cx: &mut Cx, less: bool, to: Reg, a: Reg, b: Reg, c: Reg)
    requires {
        Ready_ cx.old × RegOk cx.old to × ReadOk cx.old a × ReadOk cx.old b × ReadOk cx.old c
    }
    ensures { LineSelected cx.old cx.new (MidInst.Three (ThreeOp.Sum less) to a b c) }
{
    raise(cx, Operand::Reg { reg: c });
    let acc = cx.fresh();
    cx::materialize(cx, acc, Operand::Reg { reg: a });
    let op = chain_op(less);
    operand::apply(cx, op, Width::W64, cx::rm(acc), Operand::Reg { reg: b });
    arith::finish(cx, to, acc);
}

/// One step of a carry chain, of which only the carry is read.
pub fn carry(cx: &mut Cx, less: bool, to: Reg, a: Reg, b: Reg, c: Reg)
    requires {
        Ready_ cx.old × RegOk cx.old to × ReadOk cx.old a × ReadOk cx.old b × ReadOk cx.old c
    }
    ensures { LineSelected cx.old cx.new (MidInst.Three (ThreeOp.Carry less) to a b c) }
{
    let dst = cx.def_gpr(to);
    step(cx, less, a, b, c);
    choose::setcc(cx, x64::Cond::B, dst);
}

/// One step of a carry chain whose word and carry are both read.
pub fn sum_and_carry(cx: &mut Cx, less: bool, sum: Reg, carry: Reg, a: Reg, b: Reg, c: Reg)
    requires {
        Ready_ cx.old
        × RegOk cx.old sum
        × RegOk cx.old carry
        × ReadOk cx.old a
        × ReadOk cx.old b
        × ReadOk cx.old c
    }
    ensures { CarriesBoth chip cx.old cx.new less sum carry a b c }
{
    let acc = step(cx, less, a, b, c);
    let dst = cx.def_gpr(carry);
    choose::setcc(cx, x64::Cond::B, dst);
    arith::finish(cx, sum, acc);
}

/// `x + flag + n` by one `adc`.
fn adc_of(cx: &mut Cx, s: Size, to: Reg, x: Operand, flag: Operand, n: Operand, reader: u32)
    requires {
        Ready_ cx.old
        × RegOk cx.old to
        × OperandOk cx.old x
        × OperandOk cx.old flag
        × OperandOk cx.old n
    }
    ensures {
        (f : Value)
        → ((area : ℕ) (ρ : MidRegs) (m : Mem)
            → Past area (past_of cx.old) ρ m
            → alu_val XAlu.Adc
                (bool_byte (low_bit flag ρ))
                (size s)
                (cut (size s) (operand ρ x))
                (cut (size s) (operand ρ n))
              ≡ f area ρ m)
        → ForLines cx.old cx.new to f
    }
{
    raise_for(cx, flag, reader);
    let acc = cx.fresh();
    cx::materialize(cx, acc, x);
    operand::apply(cx, AluOp::Adc, word::width_of(s), cx::rm(acc), n);
    arith::finish(cx, to, acc);
}

/// `(x + flag) + n`, where the flag is the carry of a chain and `n` is a number.
fn number_after_chain(cx: &mut Cx, s: Size, to: Reg, sum: Operand, n: Operand) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old sum × OperandOk cx.old n }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of BinOp.Add s sum n))
    }
{
    if !is_imm(n) {
        return false;
    }
    let at = cx.at;
    let Some(made) = made::by_bin(cx, sum, at) else {
        return false;
    };
    if made.op != BinOp::Add {
        return false;
    }
    if made.s != s {
        return false;
    }
    if made::is_carry(cx, made.rhs, made.at) {
        adc_of(cx, s, to, made.lhs, made.rhs, n, at);
        return true;
    }
    if made::is_carry(cx, made.lhs, made.at) {
        adc_of(cx, s, to, made.rhs, made.lhs, n, at);
        return true;
    }
    false
}

/// `y + (flag + number)`, where the flag is the carry of a chain.
fn number_in_chain(cx: &mut Cx, s: Size, to: Reg, sum: Operand, y: Operand) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old sum × OperandOk cx.old y }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of BinOp.Add s sum y))
    }
{
    let at = cx.at;
    let Some(made) = made::by_bin(cx, sum, at) else {
        return false;
    };
    if made.op != BinOp::Add {
        return false;
    }
    if made.s != s {
        return false;
    }
    if !is_imm(made.rhs) {
        return false;
    }
    if made::is_carry(cx, made.lhs, made.at) {
        adc_of(cx, s, to, y, made.lhs, made.rhs, at);
        return true;
    }
    false
}

/// Whether a comparison that CF can say set the flag, on the line before the one at `reader`, which
/// adds it to `x`. Where a sum or a test made `x`, or a shift `y`, other rules save as much.
fn is_fresh_below(cx: &mut Cx, flag: Operand, x: Operand, y: Operand, reader: u32) -> bool
    requires { Ready_ cx.old × OperandOk cx.old flag × OperandOk cx.old x × OperandOk cx.old y }
    ensures { Did cx.old cx.new [] × (T result → OneBit cx.old flag) }
{
    let Some(set) = made::by_set_for(cx, flag, reader) else {
        return false;
    };
    let Some(borrow) = borrow_of(set) else {
        return false;
    };
    if !borrow.below || set.at < reader.saturating_sub(1) {
        return false;
    }
    !is_taken(cx, x, y, reader)
}

fn is_taken(cx: &mut Cx, x: Operand, y: Operand, reader: u32) -> bool
    requires { Ready_ cx.old × OperandOk cx.old x × OperandOk cx.old y }
    ensures { Did cx.old cx.new [] }
{
    if let Some(_) = made::by_set_for(cx, x, reader) {
        return true;
    }
    if is_made_by(cx, x, BinOp::Add, reader) {
        return true;
    }
    let at = cx.at;
    is_made_by(cx, y, BinOp::Shl, at)
}

fn is_made_by(cx: &mut Cx, x: Operand, op: BinOp, reader: u32) -> bool
    requires { Ready_ cx.old × OperandOk cx.old x }
    ensures { Did cx.old cx.new [] }
{
    match made::by_bin(cx, x, reader) {
        Some(made) => made.op == op,
        None => false,
    }
}

/// `(x + flag) + y`, as in the high word of a sum of 128 bits whose running term comes last.
fn word_after_compare(cx: &mut Cx, s: Size, to: Reg, sum: Operand, y: Operand) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old sum × OperandOk cx.old y }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of BinOp.Add s sum y))
    }
{
    let at = cx.at;
    if !made::follows_flag(cx.f, cx.first, at) {
        return false;
    }
    let Some(made) = made::by_bin(cx, sum, at) else {
        return false;
    };
    if made.op != BinOp::Add {
        return false;
    }
    if made.s != s {
        return false;
    }
    if is_fresh_below(cx, made.rhs, made.lhs, y, made.at) {
        adc_of(cx, s, to, y, made.rhs, made.lhs, made.at);
        return true;
    }
    if is_fresh_below(cx, made.lhs, made.rhs, y, made.at) {
        adc_of(cx, s, to, y, made.lhs, made.rhs, made.at);
        return true;
    }
    false
}

/// `x + flag` or `x - flag` with the flag in CF, if it can be there. Returns whether it did.
pub fn absorb(cx: &mut Cx, kind: BinOp, s: Size, to: Reg, x: Operand, flag: Operand) -> bool
    requires {
        Ready_ cx.old × RegOk cx.old to × OperandOk cx.old x × OperandOk cx.old flag × Counts kind
    }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of kind s x flag))
    }
{
    if after_compare(cx, kind, s, to, x, flag) {
        return true;
    }
    if kind != BinOp::Add {
        return false;
    }
    if number_after_chain(cx, s, to, x, flag) {
        return true;
    }
    if number_in_chain(cx, s, to, x, flag) {
        return true;
    }
    word_after_compare(cx, s, to, x, flag)
}
