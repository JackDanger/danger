//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Half of a sum, in lanes that hold the two numbers but not their sum.

ghost { from Rattle.machine.specs.Sizes use size };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Ops use bin };
ghost { from Rattle.mid.types use BinOp as Op, Operand };
ghost { from Rattle.vector.specs.Turns.Bounds use Filled, Shapely };
ghost { from Rattle.vector.specs.Groups use Held, Ready as IsReady, Shaped, Wrote, group_of };
ghost {
  from Rattle.vector.specs.Lanes.Means use Adds, Fit, Halves, Roomy, halved, join_of, step_of
};
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, turns, value_of };
ghost { from Rattle.vector.specs.View use Found };
ghost { from Rattle.vector.types use rows-means-Mean as Mean, rows-means-Sides as Sides };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::body::Body;
use crate::bounds::Bounds;
use crate::groups::{Emitter, Group, each};
use crate::turn::Turn;
use machine::{Size, Width};
use mid::{BinOp, Func, Inst, Operand, VectorOp};
use mid_func::operand::{imm, same};
use support::word;

#[derive(Clone, Copy)]
pub struct Sides {
    pub x: Operand,
    pub y: Operand,
    /// The sum is of words.
    pub wide: bool,
}

/// Half of `x + y`, or with `up` of `x + y + 1`, where both fit lanes of `w`.
#[derive(Clone, Copy)]
pub struct Mean {
    pub of: Sides,
    pub up: bool,
    pub w: Width,
}

fn is_word(s: Size) -> bool
    ensures { result ≡ true → s ≡ Size.S64 }
{
    matches!(s, Size::S64)
}

/// The same sides, wide only if the other lines are.
fn within(of: Sides, wide: bool) -> Sides
    ensures {
        (result.x ≡ of.x)
        × (result.y ≡ of.y)
        × (result.wide ≡ true → (of.wide ≡ true) × (wide ≡ true))
    }
{
    let wide = of.wide & wide;
    Sides { wide, ..of }
}

/// The narrowest lanes for numbers up to `most`, if their sum fits the lines that make it.
fn lanes_for(most: u64, wide: bool) -> Width
    ensures { Roomy result wide }
{
    if most <= 0xff {
        return Width::W8;
    }
    if most > 0xffff && wide {
        return Width::W32;
    }
    Width::W16
}

/// What the row adds that writes `a`.
fn sides(f: &Func, t: &Turn, a: Operand) -> Option<Sides>
    requires { Found f.now t.now }
    ensures { (s : Sides) → result ≡ Option.some s → Adds f.now t.now a s.x s.y s.wide }
{
    let Operand::Reg { reg } = a else {
        return None;
    };
    match t.row(f, t.writer(f, reg)?) {
        Inst::Bin {
            op: BinOp::Add,
            s,
            lhs,
            rhs,
            ..
        } => Some(Sides {
            x: lhs,
            y: rhs,
            wide: is_word(s),
        }),
        _ => None,
    }
}

/// The two numbers whose sum is one less than that of `outer`.
fn less_one(f: &Func, t: &Turn, outer: Sides) -> Option<Sides>
    requires { Found f.now t.now }
    ensures {
        (s : Sides)
        → result ≡ Option.some s
        → (outer.y ≡ Operand.Imm 1) × Adds f.now t.now outer.x s.x s.y s.wide
    }
{
    if !same(outer.y, imm(1)) {
        return None;
    }
    sides(f, t, outer.x)
}

fn fitting(f: &Func, t: &Turn, b: &Bounds, sum: Operand, of: Sides, up: bool) -> Option<Mean>
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures {
        (m : Mean) → result ≡ Option.some m → (m.of ≡ of) × (m.up ≡ up) × Fit f.now t.now b.now m
    }
{
    let (x, y) = (b.of(f, t, of.x), b.of(f, t, of.y));
    let w = lanes_for(x | y, of.wide);
    if x > word::mask(w) || y > word::mask(w) || b.of(f, t, sum) <= word::mask(w) {
        return None;
    }
    Some(Mean { of, up, w })
}

/// The shift right of `sum` by `count`, if it halves a sum that outgrows the lanes of its sides.
pub fn find(f: &Func, t: &Turn, b: &Bounds, s: Size, sum: Operand, count: u64) -> Option<Mean>
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { (m : Mean) → result ≡ Option.some m → Halves f.now t.now b.now s sum count m }
{
    if count != 1 {
        return None;
    }
    let outer = within(sides(f, t, sum)?, is_word(s));
    match less_one(f, t, outer) {
        Some(inner) => fitting(f, t, b, sum, within(inner, outer.wide), true),
        None => fitting(f, t, b, sum, outer, false),
    }
}

/// The bits that both have, or with `up` that either has.
fn join_for(up: bool) -> BinOp
    ensures { result ≡ join_of up }
{
    if up { BinOp::Or } else { BinOp::And }
}

fn step_for(up: bool) -> BinOp
    ensures { result ≡ step_of up }
{
    if up { BinOp::Sub } else { BinOp::Add }
}

fn lines(e: &mut Emitter, x: Group, y: Group, up: bool) -> Group
    requires { IsReady e.old × Held e.old x × Shaped e.old y x.w }
    ensures {
        Shaped e.new result x.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f g : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of x) f
            → Carries e.old.turns ρ (group_of y) g
            → Carries e.old.turns ρ' (group_of result) (λ j. halved x.w up (f j) (g j)))
    }
{
    let join = e.wordwise(each(join_for(up)), x, y);
    let differ = e.wordwise(each(BinOp::Xor), x, y);
    let half = e.shift(VectorOp::Shr, differ, 1);
    e.wordwise(each(step_for(up)), join, half)
}

pub fn emit(b: &mut Body, s: Size, sum: Operand, m: Mean) -> Group
    requires { Set b.old × Halves b.old.f.now b.old.t.now b.old.p.now.bounds s sum 1 m }
    ensures {
        Held b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Carries
            (turns σ)
            ρ'
            (group_of result)
            (λ j. bin Op.Shr (size s) (cut (size s) (value_of σ μ sum j)) (cut (size s) 1)))
    }
{
    let x = b.value(m.of.x, m.w);
    let y = b.value(m.of.y, m.w);
    lines(&mut b.e, x, y, m.up)
}
