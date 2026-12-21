//===- CorrelatedValuePropagation.cpp - Propagate CFG-derived info --------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The quotient and the remainder of a word that is below twice the divisor, as a sum of two
//! remainders is.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use DivOp, Inst };
ghost { from Rattle.simplify.specs.Rules.Near use BelowTwice, IsBelow };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Holding, Live, Valued, WalkOk, inst_word, no_reg, out_of, word_of
};
ghost { from Rattle.walk_rules.specs.Words use low };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known::Truth;
use crate::walk::arith::{plain, set, zext};
use crate::walk::deciding::taken;
use crate::walk::divide;
use crate::walk::divide::picked;
use crate::walk::state::{Dest, Walk};
use machine::{Size, Width};
use mid::{BinOp, Cond, Operand, Test};
use mid_func::operand::{imm, is_imm};
use support::word;

/// Not of a number, whose division the other rules fold.
pub fn is_below_twice(w: &Walk, a: Operand, d: u64) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → BelowTwice w.now a d }
{
    !is_imm(a) && w.t.values.known_of(a).hi / 2 < d
}

/// Whether the tests above show that `a` is below `by`.
pub fn is_below(w: &Walk, s: Size, a: Operand, by: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) by }
    ensures { T result → IsBelow w.now s a by }
{
    let reaches = Test::Int {
        cond: Cond::Uge,
        w: word::width_of(s),
        lhs: a,
        rhs: by,
    };
    match taken::decide(w, reaches) {
        Truth::Fails => true,
        _ => false,
    }
}

/// A word below the divisor is its own remainder.
pub fn itself(w: &mut Walk, dest: Dest, s: Size, a: Operand, by: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × IsBelow w.old s a by
    }
    ensures {
        Valued w.old w.new dest (Both_ a by) (inst_word (Inst.Div DivOp.Rem s no_reg a by)) result
    }
{
    zext(w, dest, word::width_of(s), a)
}

/// Takes the divisor off where the word is no less.
pub fn remainder(w: &mut Walk, dest: Dest, a: Operand, d: u64) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × (d < 2 ^ 64)
        × BelowTwice w.old a d
    }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (λ ρ. low Size.S64 (operand ρ a) % d)) result
    }
{
    let less = plain(w, Dest::Fresh, BinOp::Sub, Size::S64, a, imm(d));
    let below = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: a,
        rhs: imm(d),
    };
    picked(w, dest, below, a, less)
}

/// The flag of a test where the word is so small, and else a shift or a product.
pub fn quotient(w: &mut Walk, dest: Dest, a: Operand, d: u64) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (0 < d) × (d < 2 ^ 64)
    }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (λ ρ. low Size.S64 (operand ρ a) / d)) result
    }
{
    if u64::count_ones(d) == 1 || !is_below_twice(w, a, d) {
        return divide::quotient(w, dest, a, d);
    }
    let reaches = Test::Int {
        cond: Cond::Uge,
        w: Width::W64,
        lhs: a,
        rhs: imm(d),
    };
    set(w, dest, reaches)
}
