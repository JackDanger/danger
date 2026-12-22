// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps of a composition, written for two lines at once.

ghost {
  from Rattle.expand.specs.Composed use
    AreOrdered, Holds, IsBefore, MakesBoth, MakesStep, MakesSteps, ReadsBefore, sides_of
};
ghost { from Rattle.expand_theory.specs.Running use Lines as Wrote };
ghost { from Rattle.mid.specs.Graph use plain };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use Inst as MidInst };

use ids::Class;
use machine::Width;
use mid::{Func, Inst, LaneOp, Operand, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

/// The parts of an `Inst::Lanes`.
#[derive(Clone, Copy)]
pub struct Line {
    pub op: LaneOp,
    pub w: Width,
    pub dst: Reg,
    pub lhs: Operand,
    pub rhs: Operand,
}

/// Two lines of one operation. A line alone stands for both.
#[derive(Clone, Copy)]
pub struct Lines {
    pub low: Line,
    pub high: Line,
    /// Their results share a vector register, and so do the results of each step.
    pub are_halves: bool,
}

/// A word for each of two lines.
#[derive(Clone, Copy)]
pub struct Sides {
    pub low: Operand,
    pub high: Operand,
}

/// What a step reads.
#[derive(Clone, Copy)]
pub enum Source {
    Lhs,
    Rhs,
    /// A count, or 0.
    Number { bits: u64 },
    /// The result of an earlier step.
    Made { step: u32 },
}

#[derive(Clone, Copy)]
pub enum Step {
    Apply {
        op: LaneOp,
        w: Width,
        lhs: Source,
        rhs: Source,
    },
    /// A number in a register, which later passes move out of loops.
    Hold { bits: u64 },
}

fn class(are_halves: bool, half: Class) -> Class {
    if are_halves { half } else { Class::Float }
}

/// The number in two new registers.
pub fn hold(out: &mut Func, are_halves: bool, bits: u64) -> Sides
    requires { Sized out.old }
    ensures { Sized out.new × Holds out.old out.new bits result }
{
    let low = build::fresh(out, class(are_halves, Class::Low));
    hand_over(out, low, imm(bits));
    let high = build::fresh(out, class(are_halves, Class::High));
    hand_over(out, high, imm(bits));
    Sides {
        low: reg(low),
        high: reg(high),
    }
}

/// `op` of the low words, and then of the high words, each to a new register.
pub fn both(out: &mut Func, are_halves: bool, op: LaneOp, w: Width, a: Sides, b: Sides) -> Sides
    requires { Sized out.old }
    ensures { Sized out.new × MakesBoth out.old out.new op w a b result }
{
    let low = build::fresh(out, class(are_halves, Class::Low));
    build::push(out, on_lanes(op, w, low, a.low, b.low));
    let high = build::fresh(out, class(are_halves, Class::High));
    build::push(out, on_lanes(op, w, high, a.high, b.high));
    Sides {
        low: reg(low),
        high: reg(high),
    }
}

fn on_lanes(op: LaneOp, w: Width, dst: Reg, lhs: Operand, rhs: Operand) -> Inst
    ensures { result ≡ MidInst.Lanes op w dst lhs rhs }
{
    Inst::Lanes {
        op,
        w,
        dst,
        lhs,
        rhs,
    }
}

/// Step `k` writes the registers `first + 2 * k` and the next.
fn sides_of(source: Source, lines: &Lines, first: u32) -> Sides
    requires { (first ≤ REGS) × IsBefore 16 source }
    ensures { result ≡ sides_of source lines.now first }
{
    match source {
        Source::Lhs => Sides {
            low: lines.low.lhs,
            high: lines.high.lhs,
        },
        Source::Rhs => Sides {
            low: lines.low.rhs,
            high: lines.high.rhs,
        },
        Source::Number { bits } => Sides {
            low: imm(bits),
            high: imm(bits),
        },
        Source::Made { step } => {
            let id = first + 2 * step;
            Sides {
                low: reg(Reg { id }),
                high: reg(Reg { id: id + 1 }),
            }
        }
    }
}

fn write_step(out: &mut Func, lines: &Lines, first: u32, step: Step)
    requires { Sized out.old × (first ≤ REGS) × ReadsBefore 16 step }
    ensures { Sized out.new × MakesStep out.old out.new lines.now first step }
{
    match step {
        Step::Apply { op, w, lhs, rhs } => {
            let (a, b) = (sides_of(lhs, lines, first), sides_of(rhs, lines, first));
            both(out, lines.are_halves, op, w, a, b);
        }
        Step::Hold { bits } => {
            hold(out, lines.are_halves, bits);
        }
    }
}

/// Gives the results of the last step.
pub fn write(out: &mut Func, lines: &Lines, steps: &[Step]) -> Sides
    requires { Sized out.old × AreOrdered steps.now }
    ensures { Sized out.new × MakesSteps out.old out.new lines.now steps.now result }
{
    let first = out.nregs as u32;
    for index in 0..steps.len() {
        write_step(out, lines, first, steps[index]);
    }
    let step = steps.len() as u32 - 1;
    sides_of(Source::Made { step }, lines, first)
}

pub fn hand_over(out: &mut Func, dst: Reg, src: Operand)
    requires { Sized out.old }
    ensures {
        Sized out.new
        × Wrote out.old out.new (plain (MidInst.Move dst src) ∷ [])
        × (out.new.nregs ≡ out.old.nregs)
    }
{
    build::push(out, Inst::Move { dst, src });
}
