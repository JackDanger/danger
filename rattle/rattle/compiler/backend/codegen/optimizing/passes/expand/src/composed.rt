// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A step before `simplify`: an operation on lanes that the machine lacks becomes several that it
//! has, or that another round of this step composes. Two neighboring lines go together, so that
//! their steps stand side by side as the lines did.

mod narrowing;
mod recipes;
mod steps;

ghost { from Rattle.expand.specs.Composed use Avoids, IsAt, IsBeside, TookLines };
ghost { from Rattle.expand_theory.specs.Expanded use Expanded };
ghost { from Rattle.expand_theory.specs.Running use Filled, Tabled };
ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::copy_tables;
use crate::known::same_end;
use ids::{Class, Label};
use mid::{Func, Inst, LaneSet, Operand, REGS, Reg};
use mid_func::{build, lanes};
use recipes::recipe_for;
use steps::{Line, Lines};

/// A choice by `Uge` at 64 bits takes the most: to a test, its opposite, that swapped, and `Sgt`.
pub const ROUNDS: u32 = 4;

/// The line in this row, if it is on lanes.
fn line_at(f: &Func, row: u32) -> Option<Line>
    requires { Sized f.now × (row < f.now.ninsts) }
    ensures { IsAt f.now row result }
{
    match f.insts[row as usize] {
        Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        } => Some(Line {
            op,
            w,
            dst,
            lhs,
            rhs,
        }),
        _ => None,
    }
}

fn avoids(word: Operand, dst: Reg) -> bool
    ensures { T result → Avoids word dst }
{
    match word {
        Operand::Reg { reg } => reg.id != dst.id,
        Operand::Imm { .. } => true,
    }
}

/// The line in this row, if it does what `low` does and doesn't read its result.
fn line_beside(f: &Func, low: Line, row: u32, end: u32) -> Option<Line>
    requires { Sized f.now × (end ≤ f.now.ninsts) }
    ensures { IsBeside f.now low row end result }
{
    if row >= end {
        return None;
    }
    let high = line_at(f, row)?;
    if lanes::same(low.op, high.op)
        && low.w == high.w
        && avoids(high.lhs, low.dst)
        && avoids(high.rhs, low.dst)
    {
        Some(high)
    } else {
        None
    }
}

fn is_low_half(f: &Func, reg: Reg) -> bool
    requires { Sized f.now }
{
    (reg.id as usize) < REGS && f.classes[reg.id as usize] == Class::Low
}

/// Writes the line at row `first`, and the next if it goes along. Gives how many rows that was, or
/// 0 if the line stays as it is.
fn compose_at(f: &Func, out: &mut Func, first: u32, end: u32, set: &LaneSet) -> u32
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (out.old.full ≡ false → Tabled f.now out.old)
        × (first < end)
        × (end ≤ f.now.ninsts)
    }
    ensures { Sized out.new × TookLines f.now out.old out.new first end result }
{
    let Some(low) = line_at(f, first) else {
        return 0;
    };
    let Some(recipe) = recipe_for(set, low.op, low.w) else {
        return 0;
    };
    let Some(high) = line_beside(f, low, first + 1, end) else {
        let alone = Lines {
            low,
            high: low,
            are_halves: false,
        };
        let made = recipes::write(out, recipe, &alone);
        steps::hand_over(out, low.dst, made.low);
        return 1;
    };
    let both = Lines {
        low,
        high,
        are_halves: is_low_half(f, low.dst),
    };
    let made = recipes::write(out, recipe, &both);
    steps::hand_over(out, low.dst, made.low);
    steps::hand_over(out, high.dst, made.high);
    2
}

fn block(f: &Func, label: Label, out: &mut Func, set: &LaneSet)
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (label.id < f.now.nblocks)
        × (out.old.full ≡ false → Tabled f.now out.old)
    }
    ensures { Sized out.new × Filled f.now out.old out.new label.id }
{
    let insts = f.blocks[label.id as usize].insts;
    build::start(out, label);
    let mut k = 0;
    while k < insts.len {
        let row = insts.first + k;
        let rows = compose_at(f, out, row, insts.first + insts.len, set);
        if rows > 0 {
            k += rows;
        } else {
            build::push(out, f.insts[row as usize]);
            k += 1;
        }
    }
    same_end(f, label, out);
}

/// Whether `compose` would change a line.
pub fn is_wanted(f: &Func, set: &LaneSet) -> bool
    requires { Sized f.now }
{
    for row in 0..f.ninsts {
        if let Inst::Lanes { op, w, .. } = f.insts[row] {
            if recipe_for(set, op, w).is_some() {
                return true;
            }
        }
    }
    false
}

/// Writes `f` to `out`, with such lines composed. Returns whether `out` is whole.
pub fn compose(f: &Func, out: &mut Func, set: &LaneSet) -> bool
    requires { Sized f.now × Shaped f.now × Sized out.old }
    ensures { Sized out.new × (result ≡ true → Expanded (graph f.now) (graph out.new)) }
{
    copy_tables(f, out);
    for b in 0..f.nblocks {
        block(f, Label { id: b as u32 }, out, set);
    }
    !out.full
}
