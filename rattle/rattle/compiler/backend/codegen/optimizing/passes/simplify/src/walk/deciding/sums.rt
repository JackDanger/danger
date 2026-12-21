// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of a sum of two registers. `x + y` lies below `end` where `y` lies below `end - x`, and
//! does not wrap where `y` is at most `not x`, if those values are at hand.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Cond, Operand, Test-Type as Test };
ghost { from Rattle.simplify.specs.Rules.Gaps use Asked, BelowBy, SaysOf };
ghost {
  from Rattle.simplify.specs.Rules.Rooms use
    EndsBelow, EndsNear, FitsWith, FoundAs, MovedBelow, SumSays
};
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known::Truth;
use crate::walk::deciding::gaps::is_below;
use crate::walk::state::Tables;
use crate::walk::tables::value_table::{Expr, Key};
use crate::walk::tables::values::def;
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Test, UnOp};
use mid_flow::dom::Dom;
use mid_func::operand::reg;

fn found(out: &Func, t: &Tables, dom: &Dom, at: Label, expr: Expr) -> Option<Reg>
    requires { Asked out.now t.now dom.now at }
    ensures { FoundAs out.now t.now dom.now at expr result }
{
    match t.table.find(dom, &Key::Pure { expr }, at) {
        Some(Operand::Reg { reg }) => Some(reg),
        _ => None,
    }
}

/// Whether `y + strict <= room`, by ranges or by tests.
fn has_room(out: &Func, t: &Tables, dom: &Dom, at: Label, y: Reg, room: Reg, strict: u64) -> bool
    requires {
        Asked out.now t.now dom.now at
        × (y.id < out.now.nregs)
        × (room.id < out.now.nregs)
        × (strict ≤ 65)
    }
    ensures { T result → BelowBy out.now t.now dom.now at y room (pos strict) }
{
    let (most, least) = (
        t.values.known_of(reg(y)).hi,
        t.values.known_of(reg(room)).lo,
    );
    if most <= least && least - most >= strict {
        return true;
    }
    is_below(out, t, dom, at, y, room, strict as i64)
}

fn ends_below(out: &Func, t: &Tables, dom: &Dom, at: Label, x: Reg, y: Reg, end: Reg) -> bool
    requires {
        Asked out.now t.now dom.now at
        × (x.id < out.now.nregs)
        × (y.id < out.now.nregs)
        × (end.id < out.now.nregs)
    }
    ensures { T result → EndsBelow out.now t.now dom.now at x y end }
{
    let rest = Expr::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        lhs: reg(end),
        rhs: reg(x),
    };
    let Some(room) = found(out, t, dom, at, rest) else {
        return false;
    };
    has_room(out, t, dom, at, y, room, 1) && is_below(out, t, dom, at, x, end, 0)
}

fn fits(out: &Func, t: &Tables, dom: &Dom, at: Label, x: Reg, y: Reg) -> bool
    requires { Asked out.now t.now dom.now at × (x.id < out.now.nregs) × (y.id < out.now.nregs) }
    ensures { T result → FitsWith out.now t.now dom.now at x y }
{
    let (a, b) = (t.values.known_of(reg(x)).hi, t.values.known_of(reg(y)).hi);
    if a <= u64::MAX - b {
        return true;
    }
    let flipped = Expr::Un {
        op: UnOp::Not,
        s: Size::S64,
        src: x,
    };
    let Some(room) = found(out, t, dom, at, flipped) else {
        return false;
    };
    has_room(out, t, dom, at, y, room, 0)
}

/// Decides `sum < other`, for a sum of `x` and `y`.
fn sum_less(out: &Func, t: &Tables, dom: &Dom, at: Label, x: Reg, y: Reg, other: Reg) -> Truth
    requires {
        Asked out.now t.now dom.now at
        × (x.id < out.now.nregs)
        × (y.id < out.now.nregs)
        × (other.id < out.now.nregs)
    }
    ensures { SumSays out.now t.now dom.now at x y other result }
{
    if other.id == x.id || other.id == y.id {
        if fits(out, t, dom, at, x, y) {
            return Truth::Fails;
        }
        if fits(out, t, dom, at, y, x) {
            return Truth::Fails;
        }
        return Truth::Unknown;
    }
    if ends_below(out, t, dom, at, x, y, other) {
        return Truth::Holds;
    }
    if ends_below(out, t, dom, at, y, x, other) {
        return Truth::Holds;
    }
    Truth::Unknown
}

/// The most that a number adds to a sum.
const NEAR: u64 = 64;

/// Whether `x + y + by` lies below `end`. A large number takes away.
fn ends_near(
    out: &Func,
    t: &Tables,
    dom: &Dom,
    at: Label,
    x: Reg,
    y: Reg,
    by: u64,
    end: Reg,
) -> bool
    requires {
        Asked out.now t.now dom.now at
        × (x.id < out.now.nregs)
        × (y.id < out.now.nregs)
        × (end.id < out.now.nregs)
    }
    ensures { T result → EndsNear out.now t.now dom.now at x y by end }
{
    let rest = Expr::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        lhs: reg(end),
        rhs: reg(x),
    };
    let Some(room) = found(out, t, dom, at, rest) else {
        return false;
    };
    if !is_below(out, t, dom, at, x, end, 0) {
        return false;
    }
    if by <= NEAR {
        return has_room(out, t, dom, at, y, room, by + 1);
    }
    if u64::MAX - by >= t.values.known_of(reg(y)).lo {
        return false;
    }
    has_room(out, t, dom, at, y, room, 0)
}

/// Whether `sum + by < end`.
fn is_moved_below(out: &Func, t: &Tables, dom: &Dom, at: Label, sum: Reg, by: u64, end: Reg) -> bool
    requires {
        Asked out.now t.now dom.now at × (sum.id < out.now.nregs) × (end.id < out.now.nregs)
    }
    ensures { T result → MovedBelow out.now t.now dom.now at sum by end }
{
    let Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        lhs: Operand::Reg { reg: x },
        rhs: Operand::Reg { reg: y },
        ..
    } = def(out, &t.values, reg(sum))
    else {
        return false;
    };
    if ends_near(out, t, dom, at, x, y, by, end) {
        return true;
    }
    ends_near(out, t, dom, at, y, x, by, end)
}

/// Decides `a < b`, where `a` is a sum with a number added.
fn less_by_move(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, b: Reg) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) × (b.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at
          (Test.Int Cond.Ult Width.W64 (Operand.Reg a) (Operand.Reg b))
          result
    }
{
    let Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        lhs: Operand::Reg { reg: sum },
        rhs: Operand::Imm { bits },
        ..
    } = def(out, &t.values, reg(a))
    else {
        return Truth::Unknown;
    };
    if is_moved_below(out, t, dom, at, sum, bits, b) {
        return Truth::Holds;
    }
    Truth::Unknown
}

/// Decides `a < b`, by how `a` is made.
fn less_by_first(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, b: Reg) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) × (b.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at
          (Test.Int Cond.Ult Width.W64 (Operand.Reg a) (Operand.Reg b))
          result
    }
{
    match def(out, &t.values, reg(a)) {
        Inst::Bin {
            op: BinOp::Add,
            s: Size::S64,
            lhs: Operand::Reg { reg: x },
            rhs: Operand::Reg { reg: y },
            ..
        } => sum_less(out, t, dom, at, x, y, b),
        Inst::Un {
            op: UnOp::Not,
            s: Size::S64,
            src,
            ..
        } if fits(out, t, dom, at, b, src) => Truth::Fails,
        _ => Truth::Unknown,
    }
}

/// Decides `a < b`, where one is a sum of two registers.
fn less_by_sums(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, b: Reg) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) × (b.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at
          (Test.Int Cond.Ult Width.W64 (Operand.Reg a) (Operand.Reg b))
          result
    }
{
    match less_by_first(out, t, dom, at, b, a) {
        Truth::Holds => Truth::Fails,
        _ => less_by_first(out, t, dom, at, a, b),
    }
}

/// Decides `a < b`.
fn less(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, b: Reg) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) × (b.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at
          (Test.Int Cond.Ult Width.W64 (Operand.Reg a) (Operand.Reg b))
          result
    }
{
    let found = less_by_sums(out, t, dom, at, a, b);
    if found != Truth::Unknown {
        return found;
    }
    less_by_move(out, t, dom, at, a, b)
}

pub fn decide(out: &Func, t: &Tables, dom: &Dom, at: Label, test: Test) -> Truth
    requires { Asked out.now t.now dom.now at × LiveTest out.now test }
    ensures { SaysOf out.now t.now dom.now at test result }
{
    let Test::Int {
        cond,
        w: Width::W64,
        lhs: Operand::Reg { reg: a },
        rhs: Operand::Reg { reg: b },
    } = test
    else {
        return Truth::Unknown;
    };
    match cond {
        Cond::Ult => less(out, t, dom, at, a, b),
        Cond::Ugt => less(out, t, dom, at, b, a),
        Cond::Uge => less(out, t, dom, at, a, b).opposite(),
        Cond::Ule => less(out, t, dom, at, b, a).opposite(),
        _ => Truth::Unknown,
    }
}
