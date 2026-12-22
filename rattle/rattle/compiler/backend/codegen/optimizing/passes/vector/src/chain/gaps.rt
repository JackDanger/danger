// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How far a counter is from its bound, and the lines that count the turns within it.

ghost { from Rattle.expand_theory.specs.Running use Into };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.specs.Shape use Below, Shaped, Within as InTable, operand_regs };
ghost { from Rattle.mid.types use DivOp, Inst, Operand, Test-Type as Test, UnOp };
ghost { from Rattle.mid_func.specs.Filled use Room };
ghost {
  from Rattle.vector.specs.Chains use
    FitIn, GapBelow, IfOpen, MoveOf, Moving, Passing, Roomy, SidesOf, StrideBelow, SumBelow, Undoes,
    below, holding, pace, part_at, stride_at, sum_at
};
ghost { from Rattle.vector.types use chain-sums-Step as SumStep };
ghost { from Rattle.vector_theory.specs.Guards use Gives };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::chain::sums::{ONCE, Part, Step, Stride, Sum};
use crate::chain::{Chain, Gap, LONG_WAY, Motion, writes};
use expand::emit::{bin, into_new, test};
use ids::{Class, Label, Run};
use machine::{Size, Width};
use mid::{BLOCKS, Base, BinOp, Cond, DivOp, Func, INSTS, Index, Inst, Operand, Reg, Test, UnOp};
use mid_func::build;
use mid_func::operand::{imm, is_imm, reg, same};
use mid_func::regs::Regs;
use support::word;

/// How a test reads its sides.
#[derive(Clone, Copy)]
pub struct Order {
    pub w: Width,
    /// The greatest number for which the test reads the side as it stands.
    pub top: u64,
    /// 1 if the test holds of equal sides too, and else 0.
    pub slack: u64,
}

/// The two sides of a test that holds where `low` is below `high`.
#[derive(Drop)]
pub struct Sides {
    pub low: Operand,
    pub high: Operand,
    pub order: Order,
    /// It holds the other way round too.
    pub either: bool,
}

/// The condition that holds where this one has the outcome.
fn holding(cond: Cond, outcome: bool) -> Cond
    ensures { result ≡ holding cond outcome }
{
    if outcome {
        return cond;
    }
    match cond {
        Cond::Eq => Cond::Ne,
        Cond::Ne => Cond::Eq,
        Cond::Ult => Cond::Uge,
        Cond::Ule => Cond::Ugt,
        Cond::Ugt => Cond::Ule,
        Cond::Uge => Cond::Ult,
        Cond::Slt => Cond::Sge,
        Cond::Sle => Cond::Sgt,
        Cond::Sgt => Cond::Sle,
        Cond::Sge => Cond::Slt,
    }
}

/// The sides under which the condition holds.
fn sides_for(cond: Cond, w: Width, lhs: Operand, rhs: Operand) -> Option<Sides>
    ensures { SidesOf (Test.Int cond w lhs rhs) true result }
{
    let all = word::mask(w);
    let (low, high, top, slack, either) = match cond {
        Cond::Eq if same(rhs, imm(0)) => (lhs, rhs, all, 1, false),
        Cond::Eq => return None,
        Cond::Ne => (lhs, rhs, all, 0, true),
        Cond::Ult => (lhs, rhs, all, 0, false),
        Cond::Ule => (lhs, rhs, all, 1, false),
        Cond::Ugt => (rhs, lhs, all, 0, false),
        Cond::Uge => (rhs, lhs, all, 1, false),
        Cond::Slt => (lhs, rhs, all / 2, 0, false),
        Cond::Sle => (lhs, rhs, all / 2, 1, false),
        Cond::Sgt => (rhs, lhs, all / 2, 0, false),
        Cond::Sge => (rhs, lhs, all / 2, 1, false),
    };
    let order = Order { w, top, slack };
    Some(Sides {
        low,
        high,
        order,
        either,
    })
}

/// The sides under which the test has the outcome.
pub fn sides_of(test: Test, outcome: bool) -> Option<Sides>
    ensures { SidesOf test outcome result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return None;
    };
    sides_for(holding(cond, outcome), w, lhs, rhs)
}

/// A side that moves by more than this a turn is left as it is.
const MAX_STRIDE: u64 = 4096;

fn rises(step: u64) -> bool
    ensures { result ≡ true → 0 < step }
{
    0 < step && step <= MAX_STRIDE
}

/// Whether the step adds a small number, or a few times what a register holds.
fn goes_up(step: Step) -> bool {
    rises(step.by) && step.plus <= MAX_STRIDE
}

/// The step the other way.
fn back(step: Step) -> Step
    ensures { Undoes step result }
{
    Step {
        by: word::neg(step.by),
        per: step.per,
        plus: word::neg(step.plus),
    }
}

/// Whether sides that only have to differ are likelier to lie the other way round: the one that
/// stays is ahead of the one that moves, unless it is 0.
pub fn is_turned(low: Sum, low_step: Step, high: Sum, high_step: Step) -> bool {
    if high_step.is_none() {
        !rises(low_step.by) || high.is_zero()
    } else {
        rises(high_step.by) && !low.is_zero()
    }
}

/// How one side moves where the other stays.
#[derive(Clone, Copy)]
pub struct Move {
    motion: Motion,
    pace: Step,
}

fn move_beside(high: Step) -> Option<Move>
    ensures { (low : SumStep) → (low.by ≡ 0) × (low.plus ≡ 0) → MoveOf low high result }
{
    if goes_up(high) {
        let (motion, pace) = (Motion::Climbs, high);
        return Some(Move { motion, pace });
    }
    let (motion, pace) = (Motion::Closes, back(high));
    goes_up(pace).then_some(Move { motion, pace })
}

fn move_of(low: Step, high: Step) -> Option<Move>
    ensures { MoveOf low high result }
{
    if !high.is_none() {
        return if low.is_none() {
            move_beside(high)
        } else {
            None
        };
    }
    if low.is_none() {
        let (motion, pace) = (Motion::Stays, high);
        return Some(Move { motion, pace });
    }
    if goes_up(low) {
        let (motion, pace) = (Motion::Closes, low);
        return Some(Move { motion, pace });
    }
    let (motion, pace) = (Motion::Sinks, back(low));
    goes_up(pace).then_some(Move { motion, pace })
}

/// The gap, if one side stays and the other moves a little, by a stride or not at all.
pub fn moving(low: Sum, low_step: Step, high: Sum, high_step: Step, order: Order) -> Option<Gap>
    ensures { Moving low low_step high high_step order result }
{
    let Move { motion, pace } = move_of(low_step, high_step)?;
    Some(Gap {
        low,
        high,
        order,
        motion,
        by: pace.by,
        per: pace.per,
        plus: pace.plus,
        small: Operand::Imm { bits: 0 },
    })
}

/// Whether a subtraction gives the operand what it holds after the rows.
fn is_difference(f: &Func, insts: Run, a: Operand, list: &mut Regs) -> bool
    requires { Sized f.now × Shaped f.now × InTable insts f.now.ninsts × Room list.old }
    ensures { Room list.new }
{
    let mut row = insts.first + insts.len;
    while row > insts.first {
        row -= 1;
        let inst = &f.insts[row as usize];
        if writes(f, inst, a, list) {
            return matches!(
                *inst,
                Inst::Bin {
                    op: BinOp::Sub,
                    s: Size::S64,
                    ..
                }
            );
        }
    }
    false
}

/// Whether the block calls or, with `stores`, stores at an address that `a` or `b` moves.
fn has_row(f: &Func, block: Label, stores: bool, a: Operand, b: Operand) -> bool {
    let insts = f.blocks[block.id as usize % BLOCKS].insts;
    for k in 0..insts.len {
        let row = f.insts[(insts.first as usize % INSTS + k as usize % INSTS) % INSTS];
        let calls = matches!(row, Inst::Call { .. });
        if (stores && (stores_at(row, a) || stores_at(row, b))) || (!stores && calls) {
            return true;
        }
    }
    false
}

/// Whether the row stores at an address that the operand moves.
fn stores_at(row: Inst, a: Operand) -> bool {
    let Inst::Store { addr, .. } = row else {
        return false;
    };
    let by_base = matches!(addr.base, Base::Reg { reg: r } if same(reg(r), a));
    by_base || matches!(addr.index, Index::Scaled { reg: r, .. } if same(reg(r), a))
}

/// Whether the test calls where two registers are equal, and else stores at or near one of them,
/// as a `push` grows a full vector.
fn is_full(f: &Func, insts: Run, test: Test, yes: Label, no: Label) -> bool {
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return false;
    };
    let (equal, apart) = match cond {
        Cond::Eq => (yes, no),
        Cond::Ne => (no, yes),
        _ => return false,
    };
    if is_imm(rhs) || !calls(f, equal) {
        return false;
    }
    let (low, high) = (stepped_from(f, insts, lhs), stepped_from(f, insts, rhs));
    has_row(f, apart, true, lhs, rhs) || has_row(f, apart, true, low, high)
}

fn calls(f: &Func, block: Label) -> bool {
    has_row(f, block, false, imm(0), imm(0))
}

/// Whether a way takes the first arm, by the next bit of `picks`. No way goes through a call.
pub fn pick(f: &Func, yes: Label, no: Label, picks: &mut u32) -> bool {
    if calls(f, yes) != calls(f, no) {
        return calls(f, no);
    }
    let first = *picks % 2 == 0;
    *picks /= 2;
    first
}

/// The word to which a row adds a number to make `a`, as the length after an earlier `push` is
/// made, and else `a`.
fn stepped_from(f: &Func, insts: Run, a: Operand) -> Operand {
    for k in 0..insts.len {
        let row = f.insts[(insts.first as usize % INSTS + k as usize % INSTS) % INSTS];
        if let Inst::Bin {
            op: BinOp::Add,
            dst,
            lhs,
            rhs: Operand::Imm { .. },
            ..
        } = row
            && same(reg(dst), a)
        {
            return lhs;
        }
    }
    a
}

/// Whether a long way has few tests to lose.
pub fn is_sparse(c: &Chain) -> bool {
    let links = c.links.iter().take(c.len);
    c.len > LONG_WAY && links.filter(|link| link.gap.is_some()).count() < LONG_WAY
}

/// Whether the test asks for the last item, which some iterators give by another way.
fn asks_last(test: Test) -> bool {
    let Test::Int { cond, w, rhs, .. } = test else {
        return false;
    };
    matches!(cond, Cond::Ule | Cond::Ugt) && w == Width::W64 && same(rhs, imm(1))
}

/// Whether a way that pushes takes long steps, as one that empties a buffer of bits does.
pub fn drains(c: &Chain) -> bool {
    let links = c.links.iter().take(c.len);
    c.forks && links.filter_map(|link| link.gap).any(|gap| gap.by > 1)
}

/// Whether the test is such, or of a difference against 0, as a `push` tests its room. It seldom
/// fails, where another test that keeps both arms in the loop may fail in most turns.
pub fn asks_room(f: &Func, insts: Run, test: Test, arms: [Label; 2], list: &mut Regs) -> bool
    requires { Sized f.now × Shaped f.now × InTable insts f.now.ninsts × Room list.old }
    ensures { Room list.new }
{
    if asks_last(test) || is_full(f, insts, test, arms[0], arms[1]) {
        return true;
    }
    let Test::Int {
        cond: Cond::Eq | Cond::Ne,
        lhs,
        rhs,
        ..
    } = test
    else {
        return false;
    };
    same(rhs, imm(0)) && is_difference(f, insts, lhs, list)
}

pub fn part_value(out: &mut Func, part: Part) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new
        × (Whole out.new → (out.old.nregs ≤ result.id) × (result.id < out.new.nregs))
        × Gives out.old out.new (λ area ρ ρ'. ρ' result.id ≡ part_at ρ part % 2 ^ 64)
    }
{
    let of = into_new(out, part.of);
    bin(out, BinOp::Mul, Size::S64, of, imm(part.times))
}

fn stride_value(out: &mut Func, stride: Stride) -> Reg
    requires { Sized out.old × (Whole out.old → StrideBelow stride out.old.nregs) }
    ensures {
        Sized out.new
        × (Whole out.new → (out.old.nregs ≤ result.id) × (result.id < out.new.nregs))
        × Gives out.old out.new (λ area ρ ρ'. ρ' result.id ≡ stride_at ρ stride % 2 ^ 64)
    }
{
    let part = part_value(out, stride.part);
    let count = bin(out, BinOp::Add, Size::S64, part, imm(stride.more));
    if stride.high {
        bin(out, BinOp::MulHigh, Size::S64, count, stride.by)
    } else {
        bin(out, BinOp::Mul, Size::S64, count, stride.by)
    }
}

fn low_bits(out: &mut Func, from: Width, src: Reg) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Into out.old out.new (Inst.Zext from result src) result }
{
    let dst = build::fresh(out, Class::Int);
    build::push(out, Inst::Zext { from, dst, src });
    dst
}

/// The low bits of the sum.
fn value(out: &mut Func, sum: Sum, w: Width) -> Reg
    requires { Sized out.old × (Whole out.old → SumBelow sum out.old.nregs) }
    ensures {
        Sized out.new
        × (Whole out.new → (out.old.nregs ≤ result.id) × (result.id < out.new.nregs))
        × Gives out.old out.new (λ area ρ ρ'. ρ' result.id ≡ cut (width w) (sum_at ρ sum))
    }
{
    let first = part_value(out, sum.first);
    let second = part_value(out, sum.second);
    let both = bin(out, BinOp::Add, Size::S64, first, reg(second));
    let stride = stride_value(out, sum.stride);
    let all = bin(out, BinOp::Add, Size::S64, both, reg(stride));
    let src = bin(out, BinOp::Add, Size::S64, all, imm(sum.by));
    low_bits(out, w, src)
}

/// `yes` where `lhs` is below `rhs`, and else `no`.
pub fn if_below(out: &mut Func, lhs: Reg, rhs: Reg, yes: Operand, no: Operand) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new
        × (Whole out.new → (out.old.nregs ≤ result.id) × (result.id < out.new.nregs))
        × Gives out.old out.new
            (λ area ρ ρ'. ρ' result.id ≡ below (ρ lhs.id) (ρ rhs.id) (operand ρ yes) (operand ρ no))
    }
{
    let dst = build::fresh(out, Class::Int);
    let test = test(Cond::Ult, lhs, reg(rhs));
    build::push(out, Inst::Select { test, dst, yes, no });
    dst
}

/// `apart`, divided by a number above 1.
pub fn divided(out: &mut Func, apart: Reg, by: u64) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new
        × Into out.old out.new
            (Inst.Div DivOp.Div Size.S64 result (Operand.Reg apart) (Operand.Imm by))
            result
    }
{
    let dst = build::fresh(out, Class::Int);
    let lhs = Operand::Reg { reg: apart };
    let rhs = Operand::Imm { bits: by };
    let op = DivOp::Div;
    let s = Size::S64;
    build::push(
        out,
        Inst::Div {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
    );
    dst
}

fn reciprocal(out: &mut Func, src: Reg) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new × Into out.old out.new (Inst.Un UnOp.Reciprocal Size.S64 result src) result
    }
{
    let dst = build::fresh(out, Class::Int);
    let (op, s) = (UnOp::Reciprocal, Size::S64);
    build::push(out, Inst::Un { op, s, dst, src });
    dst
}

/// How many strides fit in the `apart` that a register holds, or one fewer. The division leaves the
/// loops round this one.
fn in_strides(out: &mut Func, apart: Reg, gap: Gap) -> Reg
    requires {
        Sized out.old × (Whole out.old → (apart.id < out.old.nregs) × GapBelow gap out.old.nregs)
    }
    ensures {
        Sized out.new
        × (Whole out.new → result.id < out.new.nregs)
        × Gives out.old out.new (λ area ρ ρ'. FitIn (pace ρ gap) (ρ apart.id) (ρ' result.id))
    }
{
    let (of, times) = (gap.per, gap.by);
    let most = part_value(out, Part { of, times });
    let pace = bin(out, BinOp::Add, Size::S64, most, imm(gap.plus));
    let share = reciprocal(out, pace);
    bin(out, BinOp::MulHigh, Size::S64, share, reg(apart))
}

/// How many turns fit in the `apart` that a register holds.
fn in_turns(out: &mut Func, apart: Reg, gap: Gap) -> Reg
    requires {
        Sized out.old × (Whole out.old → (apart.id < out.old.nregs) × GapBelow gap out.old.nregs)
    }
    ensures {
        Sized out.new
        × (Whole out.new → result.id < out.new.nregs)
        × Gives out.old out.new (λ area ρ ρ'. FitIn (pace ρ gap) (ρ apart.id) (ρ' result.id))
    }
{
    if !same(gap.per, ONCE) {
        return in_strides(out, apart, gap);
    }
    if gap.plus != 0 {
        return in_strides(out, apart, gap);
    }
    if gap.by > 1 {
        return divided(out, apart, gap.by);
    }
    apart
}

/// The room of a test whose sides stay: more turns than any loop takes.
const ENDLESS: u64 = 1 << 62;

/// How far the moving side may go and still pass the test, where it passes now.
fn room(out: &mut Func, gap: Gap, low: Reg, high: Reg) -> Reg
    requires {
        Sized out.old × (Whole out.old → (low.id < out.old.nregs) × (high.id < out.old.nregs))
    }
    ensures {
        Sized out.new
        × (Whole out.new → result.id < out.new.nregs)
        × Gives out.old out.new (λ area ρ ρ'. Roomy gap (ρ low.id) (ρ high.id) (ρ' result.id))
    }
{
    match gap.motion {
        Motion::Closes => {
            let apart = bin(out, BinOp::Sub, Size::S64, high, reg(low));
            let less = imm(word::sub(gap.order.slack, 1));
            bin(out, BinOp::Add, Size::S64, apart, less)
        }
        Motion::Climbs => {
            let top = into_new(out, imm(gap.order.top));
            bin(out, BinOp::Sub, Size::S64, top, reg(high))
        }
        Motion::Sinks => low,
        Motion::Stays => into_new(out, imm(ENDLESS)),
    }
}

/// `count` where the test passes now, and else 0.
fn if_open(out: &mut Func, order: Order, low: Reg, high: Reg, count: Reg) -> Reg
    requires {
        Sized out.old
        × (Whole out.old
            → (low.id < out.old.nregs) × (high.id < out.old.nregs) × (count.id < out.old.nregs))
    }
    ensures {
        Sized out.new
        × (Whole out.new → (out.old.nregs ≤ result.id) × (result.id < out.new.nregs))
        × Gives out.old out.new
            (λ area ρ ρ'. IfOpen order (ρ low.id) (ρ high.id) (ρ count.id) (ρ' result.id))
    }
{
    let top = into_new(out, imm(order.top));
    let read = if_below(out, top, high, imm(0), reg(count));
    if order.slack == 0 {
        if_below(out, low, high, reg(read), imm(0))
    } else {
        if_below(out, high, low, imm(0), reg(read))
    }
}

/// The product of two numbers up to this one fits a word.
pub const HALF: u64 = 0xffff_ffff;

/// `count` where `small` is at most `HALF`, and else 0.
fn if_small(out: &mut Func, small: Operand, count: Reg) -> Reg
    requires {
        Sized out.old
        × (Whole out.old → Below out.old.nregs (operand_regs small) × (count.id < out.old.nregs))
    }
    ensures {
        Sized out.new
        × (Whole out.new → (out.old.nregs ≤ result.id) × (result.id < out.new.nregs))
        × Gives out.old out.new
            (λ area ρ ρ'. ρ' result.id ≡ below 4294967295 (operand ρ small) 0 (ρ count.id))
    }
{
    let half = into_new(out, imm(HALF));
    let value = into_new(out, small);
    if_below(out, half, value, imm(0), reg(count))
}

/// Whether the gap's room tells a short run better than that of an earlier one, if there is one.
pub fn may_lead(gap: Gap, has_earlier: bool, drains: bool) -> bool {
    let tells_less = has_earlier && gap.high.is_within(u64::MAX);
    gap.motion == Motion::Closes && !tells_less && (gap.by > 1 || !drains)
}

/// How many turns are sure to pass the test, or fewer.
pub fn turns_within(out: &mut Func, gap: Gap) -> Reg
    requires { Sized out.old × (Whole out.old → GapBelow gap out.old.nregs) }
    ensures {
        Sized out.new
        × (Whole out.new → (out.old.nregs ≤ result.id) × (result.id < out.new.nregs))
        × Gives out.old out.new (λ area ρ ρ'. Passing ρ gap (ρ' result.id))
    }
{
    let low = value(out, gap.low, gap.order.w);
    let high = value(out, gap.high, gap.order.w);
    let apart = room(out, gap, low, high);
    let later = in_turns(out, apart, gap);
    let count = bin(out, BinOp::Add, Size::S64, later, imm(1));
    let open = if_open(out, gap.order, low, high, count);
    if_small(out, gap.small, open)
}
