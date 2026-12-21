// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A difference of two flags is 1, 0 or -1, as an ordering is. A test of it against a number is
//! then stated of what the flags test.

ghost { from Rattle.simplify.specs.Rules.Pairs use SameTest };
ghost { from Rattle.simplify.specs.Rules.Ways use Fixed, OfFlags, Thirds, WayIs };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost { from Rattle.walk_rules.specs.Lemmas.Tests use tests };

use crate::values::eval;
use crate::walk::deciding::ways::{Way, chosen, is_equality};
use crate::walk::tables::values::{Values, def};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Operand, Test, UnOp};
use mid_func::operand::{reg, same_test};
use support::word;

fn fixed(holds: bool) -> Way
    ensures { Fixed holds result }
{
    if holds { Way::Always } else { Way::Never }
}

/// `up` where the first test alone holds, `down` where the second does, and else `level`.
fn by_thirds(first: Test, second: Test, up: bool, level: bool, down: bool) -> Way
    ensures { Thirds first second up level down result }
{
    let other = Way::When { test: second };
    let with = chosen(other, fixed(level), fixed(up));
    let without = chosen(other, fixed(down), fixed(level));
    chosen(Way::When { test: first }, with, without)
}

/// Two words with their bytes turned are equal where the words are.
fn unswapped(out: &Func, v: &Values, test: Test) -> Test
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { SameTest out.now v.now test result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return test;
    };
    let Inst::Un {
        op: UnOp::SwapBytes,
        s,
        src: a,
        ..
    } = def(out, v, lhs)
    else {
        return test;
    };
    let Inst::Un {
        op: UnOp::SwapBytes,
        s: size,
        src: b,
        ..
    } = def(out, v, rhs)
    else {
        return test;
    };
    if !is_equality(cond) || s != size || w != word::width_of(s) {
        return test;
    }
    Test::Int {
        cond,
        w,
        lhs: reg(a),
        rhs: reg(b),
    }
}

/// A search for the first words that differ compares half words as whole ones.
fn as_whole(out: &Func, v: &Values, test: Test) -> Test
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { SameTest out.now v.now test result }
{
    let Test::Int {
        cond,
        w: Width::W32,
        lhs,
        rhs,
    } = test
    else {
        return test;
    };
    if !is_equality(cond) {
        return test;
    }
    if !v.known_of(lhs).fits(Width::W32) || !v.known_of(rhs).fits(Width::W32) {
        return test;
    }
    let w = Width::W64;
    Test::Int { cond, w, lhs, rhs }
}

fn passes(out: &Func, v: &Values, x: Operand, cond: Cond, w: Width, n: u64) -> Way
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { WayIs out.now v.now x (λ y. tests cond w y n) result }
{
    let Inst::Bin {
        op: BinOp::Sub,
        s,
        lhs,
        rhs,
        ..
    } = def(out, v, x)
    else {
        return Way::Unknown;
    };
    let Inst::Set { test: first, .. } = def(out, v, lhs) else {
        return Way::Unknown;
    };
    let Inst::Set { test: second, .. } = def(out, v, rhs) else {
        return Way::Unknown;
    };
    let up = eval::compare(cond, w, 1, n);
    let level = eval::compare(cond, w, 0, n);
    let down = eval::compare(cond, w, word::mask(word::width_of(s)), n);
    by_thirds(first, second, up, level, down)
}

/// The test that the flags' operands pass where `x` passes this one.
pub fn restated(out: &Func, v: &Values, x: Operand, cond: Cond, w: Width, n: u64) -> Option<Test>
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { OfFlags out.now v.now x cond w n result }
{
    let Way::When { test } = passes(out, v, x, cond, w, n) else {
        return None;
    };
    let plain = unswapped(out, v, test);
    if same_test(plain, test) {
        return Some(test);
    }
    Some(as_whole(out, v, plain))
}
