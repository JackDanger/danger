// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test of room for one more, as `capacity < len + 1`, reads the length itself.

ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use WalkOk, out_of };

use crate::walk::state::Walk;
use crate::walk::tables::values::def;
use machine::{Size, Width};
use mid::{BinOp, Cond, Inst, Operand, Test};

/// `a < x + 1` is `a <= x` where the sum does not wrap. Later walks may not know that, so the test
/// keeps it. A counter's test stays as the steps on loops read it.
pub fn lowered(w: &Walk, test: Test) -> Test
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { KeptTest w.now w.now test result }
{
    let Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs,
        rhs,
    } = test
    else {
        return test;
    };
    let Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        lhs: x,
        rhs: Operand::Imm { bits: 1 },
        ..
    } = def(w.out, &w.t.values, rhs)
    else {
        return test;
    };
    let is_loaded = matches!(def(w.out, &w.t.values, x), Inst::Load { .. });
    if !is_loaded || w.t.values.known_of(x).hi == u64::MAX {
        return test;
    }
    Test::Int {
        cond: Cond::Ule,
        w: Width::W64,
        lhs,
        rhs: x,
    }
}
