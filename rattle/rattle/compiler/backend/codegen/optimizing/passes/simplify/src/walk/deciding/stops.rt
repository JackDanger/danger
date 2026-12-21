// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A counter that has not passed a number differs from it just where it is below it, which is the
//! test that the steps on loops read.

ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };

use crate::walk::state::Walk;
use crate::walk::tables::values::def;
use machine::Width;
use mid::{BLOCKS, BinOp, Cond, Inst, Operand, Test};

/// Whether a sum with a number wrote the word, and the block is in a loop.
fn is_step(w: &Walk, x: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) x }
{
    let adds = matches!(
        def(w.out, &w.t.values, x),
        Inst::Bin {
            op: BinOp::Add,
            rhs: Operand::Imm { .. },
            ..
        }
    );
    adds && w.analyses.loops.depth[w.block.id as usize % BLOCKS] > 0
}

/// A test against 0 or 1 has its own short form.
const MIN_STOP: u64 = 2;

pub fn by_order(w: &Walk, test: Test) -> Test
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { KeptTest w.now w.now test result }
{
    let Test::Int {
        cond,
        w: Width::W64,
        lhs,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return test;
    };
    if w.t.values.known_of(lhs).hi > bits {
        return test;
    }
    if bits < MIN_STOP || !is_step(w, lhs) {
        return test;
    }
    let order = match cond {
        Cond::Eq => Cond::Uge,
        Cond::Ne => Cond::Ult,
        _ => return test,
    };
    Test::Int {
        cond: order,
        w: Width::W64,
        lhs,
        rhs: Operand::Imm { bits },
    }
}
