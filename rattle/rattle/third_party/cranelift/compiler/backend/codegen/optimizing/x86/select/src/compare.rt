// Modified by Anthropic, 2026-12-14

//! A test as a comparison instruction and the condition code that says whether it holds.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.mid.types use Cond as MidCond, Operand, Test-Type as Test };
ghost {
  from Rattle.select_base.specs.Views use Emitted, Fine, OperandOk, ReadOk, SameFrame, TestOk
};
ghost { from Rattle.wide_x64_low.specs.Low use LowInst as X64Inst };
ghost { from Rattle.x64.types use Cond as X64Cond };
ghost { from Rattle.x64_select.specs.At use Did, Ready as Ready_ };
ghost { from Rattle.x64_select.specs.Extending use Unextends };
ghost { from Rattle.x64_select.specs.Narrowing use IsUnsigned, Narrows };
ghost { from Rattle.x64_select.specs.Views use Flagged, IsEquality, SameTest, says_of };
ghost { from Rattle.x64_select.types use compare-Holds as Holds };
ghost { from Rattle.x64_select_theory.specs.Conds use after_cmp, after_test, swapped_cond };
ghost {
  from Rattle.x64_select_theory.specs.Lemmas.Rules.FloatKit use says_alone, says_of as float_says
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::cx::Cx;
use crate::ints::{carry, keys, one_bit, overflow};
use crate::made::Extended;
use crate::{cx, made, operand};
use machine::{Float, Width};
use mid::{BinOp, FloatCond, Func, Inst, Operand, Reg, Test};
use mid_func::operand::{imm, is_imm, same};
use select_base::chip::Forms;
use support::word;
use x64::{AluOp, Cond, Op};
use x64_support::negated;

#[derive(Drop)]
pub enum Holds {
    When { cond: Cond },
    /// `E` and `Np`, as after a comparison of equal floats.
    OrderedEq,
    /// `Ne` or `P`.
    UnorderedOrNe,
}

/// The condition after `cmp lhs, rhs`.
fn after_cmp(cond: mid::Cond) -> Cond
    ensures { result ≡ after_cmp cond }
{
    match cond {
        mid::Cond::Eq => Cond::E,
        mid::Cond::Ne => Cond::Ne,
        mid::Cond::Ult => Cond::B,
        mid::Cond::Ule => Cond::Be,
        mid::Cond::Ugt => Cond::A,
        mid::Cond::Uge => Cond::Ae,
        mid::Cond::Slt => Cond::L,
        mid::Cond::Sle => Cond::Le,
        mid::Cond::Sgt => Cond::G,
        mid::Cond::Sge => Cond::Ge,
    }
}

/// The condition after `test r, r`. `Slt` and `Sge` read the sign flag alone, so that a
/// `test` after an addition can be dropped.
fn after_test(cond: mid::Cond) -> Cond
    ensures { result ≡ after_test cond }
{
    match cond {
        mid::Cond::Slt => Cond::S,
        mid::Cond::Sge => Cond::Ns,
        _ => after_cmp(cond),
    }
}

/// The condition on swapped operands.
fn swapped(cond: mid::Cond) -> mid::Cond
    ensures { result ≡ swapped_cond cond }
{
    match cond {
        mid::Cond::Eq | mid::Cond::Ne => cond,
        mid::Cond::Ult => mid::Cond::Ugt,
        mid::Cond::Ule => mid::Cond::Uge,
        mid::Cond::Ugt => mid::Cond::Ult,
        mid::Cond::Uge => mid::Cond::Ule,
        mid::Cond::Slt => mid::Cond::Sgt,
        mid::Cond::Sle => mid::Cond::Sge,
        mid::Cond::Sgt => mid::Cond::Slt,
        mid::Cond::Sge => mid::Cond::Sle,
    }
}

/// The same test under a condition that reads one flag. `cmov` and `set` take two steps for `A`
/// and `Be`, which read two.
pub fn on_one_flag(test: Test) -> Test
    ensures { SameTest test result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return test;
    };
    let from_next = match cond {
        mid::Cond::Ugt => mid::Cond::Uge,
        mid::Cond::Ule => mid::Cond::Ult,
        _ => return test,
    };
    match rhs {
        Operand::Reg { .. } if !is_imm(lhs) => Test::Int {
            cond: swapped(cond),
            w,
            lhs: rhs,
            rhs: lhs,
        },
        Operand::Imm { bits } if bits < word::mask(w) / 2 && bits < MAX_BOUND => Test::Int {
            cond: from_next,
            w,
            lhs,
            rhs: imm(bits + 1),
        },
        _ => test,
    }
}

/// A number up to this fits an instruction.
const MAX_BOUND: u64 = 0x7FFF_FFFF;

pub fn compare(cx: &mut Cx, test: Test) -> Holds
    requires { Ready_ cx.old × TestOk cx.old test }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code test result)
    }
{
    if let Some(o) = overflow::of_test(cx, test) {
        overflow::redo(cx, o);
        let cond = overflow::when(o);
        return Holds::When { cond };
    }
    of_sides(cx, test)
}

/// `compare`, where it is known whether the test asks for an overflow.
pub fn compare_known(cx: &mut Cx, test: Test, overflows: bool) -> Holds
    requires { Ready_ cx.old × TestOk cx.old test }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code test result)
    }
{
    if overflows {
        compare(cx, test)
    } else {
        of_sides(cx, test)
    }
}

fn of_sides(cx: &mut Cx, test: Test) -> Holds
    requires { Ready_ cx.old × TestOk cx.old test }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code test result)
    }
{
    match test {
        Test::Float { cond, f, lhs, rhs } => floats(cx, cond, f, lhs, rhs),
        Test::Int { cond, w, lhs, rhs } => {
            let cond = as_narrow(cx, cond, w, lhs, rhs);
            Holds::When { cond }
        }
    }
}

/// Compares `rhs` with `lhs`, so that less is `A` and less or equal `Ae`, both false if unordered.
fn floats(cx: &mut Cx, cond: FloatCond, f: Float, lhs: Reg, rhs: Reg) -> Holds
    requires { Ready_ cx.old × ReadOk cx.old lhs × ReadOk cx.old rhs }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code (Test.Float cond f lhs rhs) result)
    }
{
    let b = operand::xm_operand(cx, f, lhs);
    let a = cx.use_xmm(rhs);
    cx.op(Op::Ucomis { f, a, b });
    if lhs.id == rhs.id {
        of_one(cond)
    } else {
        of_two(cond)
    }
}

fn of_two(cond: FloatCond) -> Holds
    ensures { float_says cond ≡ says_of result }
{
    match cond {
        FloatCond::Eq => Holds::OrderedEq,
        FloatCond::Ne => Holds::UnorderedOrNe,
        FloatCond::Lt => Holds::When { cond: Cond::A },
        FloatCond::Le => Holds::When { cond: Cond::Ae },
    }
}

/// A float equals itself unless it is unordered.
fn of_one(cond: FloatCond) -> Holds
    ensures { says_alone cond ≡ says_of result }
{
    match cond {
        FloatCond::Eq => Holds::When { cond: Cond::Np },
        FloatCond::Ne => Holds::When { cond: Cond::P },
        FloatCond::Lt => Holds::When { cond: Cond::A },
        FloatCond::Le => Holds::When { cond: Cond::Ae },
    }
}

/// How far back a sum or a difference is looked for whose flags could serve.
const MAX_DISTANCE: u32 = 4;

/// Whether the instruction's flags could serve a comparison of `a` with `b`.
fn could_serve(inst: &Inst, a: Reg, b: Reg) -> bool {
    let Inst::Bin {
        op,
        dst,
        lhs,
        rhs,
        ..
    } = *inst
    else {
        return false;
    };
    match op {
        BinOp::Sub => cx::is_reg(lhs, a) && cx::is_reg(rhs, b),
        BinOp::Add => dst.id == a.id && (cx::is_reg(lhs, b) || cx::is_reg(rhs, b)),
        _ => false,
    }
}

/// Whether the nearest such instruction of the rows from `first` to `point` serves the operands in
/// the other order.
fn wants_swap(f: &Func, first: u32, point: u32, lhs: Operand, rhs: Operand) -> bool
    requires { Sized f.now × (point ≤ INSTS) }
{
    let (Operand::Reg { reg: a }, Operand::Reg { reg: b }) = (lhs, rhs) else {
        return false;
    };
    let mut at = point;
    while at > first && point - at < MAX_DISTANCE {
        at -= 1;
        let inst = &f.insts[at as usize];
        if could_serve(inst, a, b) {
            return false;
        }
        if could_serve(inst, b, a) {
            return true;
        }
    }
    false
}

fn asks_zero(cond: mid::Cond, rhs: Operand) -> bool
    ensures { T result → (rhs ≡ Operand.Imm 0) × IsEquality cond }
{
    same(rhs, imm(0)) && (cond == mid::Cond::Eq || cond == mid::Cond::Ne)
}

/// A select of two keys gives way to their order.
fn against_zero(cx: &mut Cx, cond: mid::Cond, w: Width, lhs: Operand) -> Cond
    requires { Ready_ cx.old × OperandOk cx.old lhs × IsEquality cond }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code
                  (Test.Int cond w lhs (Operand.Imm 0))
                  (Holds.When result))
    }
{
    if let Some(k) = keys::of_operand(cx, lhs) {
        let is_set = keys::compare(cx, k);
        return if cond == mid::Cond::Ne {
            is_set
        } else {
            negated(is_set)
        };
    }
    against_carry(cx, cond, w, lhs)
}

/// The carry of a step goes back to CF, where the step may have left it.
fn against_carry(cx: &mut Cx, cond: mid::Cond, w: Width, lhs: Operand) -> Cond
    requires { Ready_ cx.old × OperandOk cx.old lhs × IsEquality cond }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code
                  (Test.Int cond w lhs (Operand.Imm 0))
                  (Holds.When result))
    }
{
    let at = cx.at;
    if !made::is_carry(cx, lhs, at) {
        return against_made(cx, cond, w, lhs);
    }
    carry::raise(cx, lhs);
    if cond == mid::Cond::Ne {
        Cond::B
    } else {
        negated(Cond::B)
    }
}

/// A difference is 0 where its operands are equal, and an `And` gives way to a test of its operand.
fn against_made(cx: &mut Cx, cond: mid::Cond, w: Width, lhs: Operand) -> Cond
    requires { Ready_ cx.old × OperandOk cx.old lhs × IsEquality cond }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code
                  (Test.Int cond w lhs (Operand.Imm 0))
                  (Holds.When result))
    }
{
    let at = cx.at;
    let Some(made) = made::by_bin(cx, lhs, at) else {
        return in_order(cx, cond, w, lhs, imm(0), at);
    };
    if made.op == BinOp::Sub && word::bytes(w) <= word::bytes(word::width_of(made.s)) {
        return in_order(cx, cond, w, made.lhs, made.rhs, made.at);
    }
    if made.op == BinOp::And {
        if let Some(is_set) = one_bit::test(cx, w, made) {
            return if cond == mid::Cond::Ne {
                is_set
            } else {
                negated(is_set)
            };
        }
    }
    in_order(cx, cond, w, lhs, imm(0), at)
}

/// A longer number after a 16-bit operation stalls the decoder.
const MAX_SHORT: u64 = 0x7F;

fn is_unsigned(cond: mid::Cond) -> bool
    ensures { T result → IsUnsigned cond }
{
    match cond {
        mid::Cond::Slt | mid::Cond::Sle | mid::Cond::Sgt | mid::Cond::Sge => false,
        _ => true,
    }
}

/// The width of the load that a comparison with a number reads, where that serves too.
/// The load then folds into the comparison.
fn narrowest(cx: &mut Cx, cond: mid::Cond, w: Width, lhs: Operand, rhs: Operand) -> Width
    requires { Ready_ cx.old × OperandOk cx.old lhs }
    ensures { Did cx.old cx.new [] × Narrows cx.old cond w lhs rhs result }
{
    let Operand::Imm { bits } = rhs else {
        return w;
    };
    if !is_unsigned(cond) {
        return w;
    }
    let Some(loaded) = operand::load_of(cx, lhs) else {
        return w;
    };
    if bits > word::mask(loaded.w) {
        return w;
    }
    if word::bytes(loaded.w) > word::bytes(w) {
        return w;
    }
    if loaded.w == Width::W16 && bits > MAX_SHORT {
        return w;
    }
    loaded.w
}

/// The extension that a comparison with a number reads, where its source serves too.
fn extension(cx: &mut Cx, cond: mid::Cond, w: Width, lhs: Operand, rhs: Operand) -> Option<Extended>
    requires { Ready_ cx.old × OperandOk cx.old lhs }
    ensures { Did cx.old cx.new [] × Unextends cx.old cond w lhs rhs result }
{
    let Operand::Imm { bits } = rhs else {
        return None;
    };
    if !is_unsigned(cond) {
        return None;
    }
    let found = made::by_zext(cx, lhs)?;
    if bits > word::mask(found.from) {
        return None;
    }
    if word::bytes(found.from) > word::bytes(w) {
        return None;
    }
    if found.from == Width::W16 && bits > MAX_SHORT {
        return None;
    }
    Some(found)
}

/// Compares at the least width that says the same.
fn as_narrow(cx: &mut Cx, cond: mid::Cond, w: Width, lhs: Operand, rhs: Operand) -> Cond
    requires { Ready_ cx.old × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code (Test.Int cond w lhs rhs) (Holds.When result))
    }
{
    if let Some(low) = extension(cx, cond, w, lhs, rhs) {
        return by_sign(cx, cond, low.from, Operand::Reg { reg: low.src }, rhs);
    }
    let narrow = narrowest(cx, cond, w, lhs, rhs);
    by_sign(cx, cond, narrow, lhs, rhs)
}

/// Whether the test holds of the numbers whose highest bit is set.
fn asks_negative(cond: mid::Cond, w: Width, _lhs: Operand, rhs: Operand) -> bool
    ensures {
        T result
        → SameTest (Test.Int cond w _lhs rhs) (Test.Int MidCond.Slt w _lhs (Operand.Imm 0))
    }
{
    let most = word::mask(w) / 2;
    match cond {
        mid::Cond::Ugt => same(rhs, imm(most)),
        mid::Cond::Uge => same(rhs, imm(most + 1)),
        _ => false,
    }
}

/// Whether the test holds of the numbers whose highest bit is clear.
fn asks_not_negative(cond: mid::Cond, w: Width, _lhs: Operand, rhs: Operand) -> bool
    ensures {
        T result
        → SameTest (Test.Int cond w _lhs rhs) (Test.Int MidCond.Sge w _lhs (Operand.Imm 0))
    }
{
    let most = word::mask(w) / 2;
    match cond {
        mid::Cond::Ule => same(rhs, imm(most)),
        mid::Cond::Ult => same(rhs, imm(most + 1)),
        _ => false,
    }
}

/// An unsigned comparison with the middle of the range reads the sign, which takes no number.
fn by_sign(cx: &mut Cx, cond: mid::Cond, w: Width, lhs: Operand, rhs: Operand) -> Cond
    requires { Ready_ cx.old × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code (Test.Int cond w lhs rhs) (Holds.When result))
    }
{
    if asks_negative(cond, w, lhs, rhs) {
        integers(cx, mid::Cond::Slt, w, lhs, imm(0))
    } else if asks_not_negative(cond, w, lhs, rhs) {
        integers(cx, mid::Cond::Sge, w, lhs, imm(0))
    } else {
        integers(cx, cond, w, lhs, rhs)
    }
}

fn integers(cx: &mut Cx, cond: mid::Cond, w: Width, lhs: Operand, rhs: Operand) -> Cond
    requires { Ready_ cx.old × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code (Test.Int cond w lhs rhs) (Holds.When result))
    }
{
    let at = cx.at;
    if asks_zero(cond, rhs) {
        against_zero(cx, cond, w, lhs)
    } else if wants_swap(cx.f, cx.first, at, lhs, rhs) {
        in_order(cx, swapped(cond), w, rhs, lhs, at)
    } else {
        in_order(cx, cond, w, lhs, rhs, at)
    }
}

/// Compares `lhs` with `rhs`, which the instruction at `reader` reads.
pub fn in_order(
    cx: &mut Cx,
    cond: mid::Cond,
    w: Width,
    lhs: Operand,
    rhs: Operand,
    reader: u32,
) -> Cond
    requires { Ready_ cx.old × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures flagged {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Flagged cx.old cx.new code (Test.Int cond w lhs rhs) (Holds.When result))
    }
    ensures below { cond ≡ MidCond.Ult → result ≡ X64Cond.B }
{
    let op = AluOp::Cmp;
    if operand::folds(cx, w, lhs, reader) {
        let dst = operand::rm_for(cx, w, lhs, reader);
        operand::apply(cx, op, w, dst, rhs);
        return after_cmp(cond);
    }
    let dst = cx::in_gpr(cx, lhs);
    match rhs {
        Operand::Imm { bits: 0 } => {
            let a = cx::rm(dst);
            cx.op(Op::Test { w, a, b: dst });
            return after_test(cond);
        }
        Operand::Imm { .. } => operand::apply(cx, op, w, cx::rm(dst), rhs),
        Operand::Reg { .. } => {
            let src = operand::rm_for(cx, w, rhs, reader);
            cx.op(Op::Alu { op, w, dst, src });
        }
    }
    after_cmp(cond)
}
