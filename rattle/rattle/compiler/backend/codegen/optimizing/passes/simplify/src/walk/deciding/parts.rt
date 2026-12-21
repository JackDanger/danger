// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A product by a number fits a part of its word just where the factor is small enough.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.types use BinOp, Cond, Operand, Test-Type as Test };
ghost { from std.Bool use cond };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost { from Rattle.simplify.specs.Walk.Conditions.Cheaper use Made };
ghost { from Rattle.simplify.specs.Walk.Conditions.Parts use Asks, Cut, Extended, Times };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of, values_of };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from std.Logic use ◌⊎◌ };
ghost { from RattleLemmas.Options use IfSome };

use crate::diamonds::checked::check_of;
use crate::walk::arith;
use crate::walk::deciding::cheaper::is_made;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::def;
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Cond, Inst, Operand, Test};
use mid_func::operand::{imm, reg, same};
use support::word;

#[derive(Clone, Copy)]
pub struct Scaled {
    pub a: Operand,
    pub by: u64,
}

/// The low bits of a word.
#[derive(Clone, Copy)]
pub struct Part {
    pub w: Width,
    pub of: Operand,
}

fn scaled(w: &Walk, product: Operand) -> Option<Scaled>
    requires { WalkOk w.now × Live (out_of w.now) product }
    ensures { IfSome result (Times w.now product) }
{
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, product)
    else {
        return None;
    };
    let Size::S64 = s else {
        return None;
    };
    let Operand::Imm { bits } = rhs else {
        return None;
    };
    match op {
        BinOp::Mul if bits > 0 && bits <= 0xffff_ffff => Some(Scaled { a: lhs, by: bits }),
        BinOp::Shl if bits < 32 => Some(Scaled {
            a: lhs,
            by: 1 << bits,
        }),
        _ => None,
    }
}

fn cut(w: &Walk, x: Operand) -> Option<Part>
    requires { WalkOk w.now × Live (out_of w.now) x }
    ensures { IfSome result (Cut w.now x) }
{
    let Inst::Zext { from, src, .. } = def(w.out, &w.t.values, x) else {
        return None;
    };
    if word::bits(from) > 32 {
        return None;
    }
    Some(Part {
        w: from,
        of: reg(src),
    })
}

fn extended(w: &Walk, x: Operand) -> Option<Part>
    requires { WalkOk w.now × Live (out_of w.now) x }
    ensures { IfSome result (Extended w.now x) }
{
    let Inst::Sext { from, to, src, .. } = def(w.out, &w.t.values, x) else {
        return None;
    };
    let Size::S64 = to else {
        return None;
    };
    if word::bits(from) > 32 {
        return None;
    }
    Some(Part {
        w: from,
        of: reg(src),
    })
}

/// Both sides of a test whether two words are alike.
#[derive(Clone, Copy)]
pub struct Asked {
    pub differs: bool,
    pub lhs: Operand,
    pub rhs: Operand,
}

fn asked(test: Test) -> Option<Asked>
    ensures { IfSome result (Asks test) }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return None;
    };
    let Width::W64 = w else {
        return None;
    };
    match cond {
        Cond::Eq => Some(Asked {
            differs: false,
            lhs,
            rhs,
        }),
        Cond::Ne => Some(Asked {
            differs: true,
            lhs,
            rhs,
        }),
        _ => None,
    }
}

fn bounded(above: bool, w: Width, lhs: Operand, most: u64) -> Test
    ensures { result ≡ Test.Int (cond above Cond.Ugt Cond.Ule) w lhs (Operand.Imm most) }
{
    let rhs = imm(most);
    if above {
        let cond = Cond::Ugt;
        return Test::Int { cond, w, lhs, rhs };
    }
    let cond = Cond::Ule;
    Test::Int { cond, w, lhs, rhs }
}

/// The test of an unsigned product.
pub fn of_unsigned(w: &Walk, test: Test) -> Test
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { KeptTest w.now w.now test result }
{
    let Some(sides) = asked(test) else {
        return test;
    };
    let Some(part) = cut(w, sides.lhs) else {
        return test;
    };
    if !same(part.of, sides.rhs) {
        return test;
    }
    let Some(times) = scaled(w, sides.rhs) else {
        return test;
    };
    if !w.t.values.known_of(times.a).fits(part.w) {
        return test;
    }
    bounded(
        sides.differs,
        part.w,
        times.a,
        word::mask(part.w) / times.by,
    )
}

/// Whether the part's low bits are those of the product, which a shorter line may have made too.
fn is_low(w: &Walk, part: Part, product: Operand, times: Scaled, factor: Part) -> bool
    requires { WalkOk w.now × Live (out_of w.now) part.of × Live (out_of w.now) factor.of }
    ensures {
        T result
        → (part.of ≡ product)
          ⊎ Made
              (out_of w.now)
              (values_of w.now)
              part.of BinOp.Mul Size.S32 factor.of
              (Operand.Imm times.by)
    }
{
    if same(part.of, product) {
        return true;
    }
    let by = imm(times.by);
    is_made(
        w.out,
        &w.t.values,
        part.of,
        BinOp::Mul,
        Size::S32,
        factor.of,
        by,
    )
}

/// Lanes have no flag for overflow. Later walks, and a check before a panic, leave the test to
/// selection, which has one.
fn may_widen(w: &Walk) -> bool {
    w.stage == Stage::Early
        && w.analyses.loops.depth[w.block.id as usize % BLOCKS] > 0
        && check_of(w.f, w.block).is_none()
}

/// The test of a signed one. The factors that fit lie from `-below` on.
pub fn of_signed(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    if !may_widen(w) {
        return test;
    }
    let Some(sides) = asked(test) else {
        return test;
    };
    let Some(part) = extended(w, sides.lhs) else {
        return test;
    };
    let Some(times) = scaled(w, sides.rhs) else {
        return test;
    };
    let Some(factor) = extended(w, times.a) else {
        return test;
    };
    if factor.w != part.w {
        return test;
    }
    if !is_low(w, part, sides.rhs, times, factor) {
        return test;
    }
    let half = word::mask(part.w) / 2;
    let below = imm((half + 1) / times.by);
    let moved = arith::bin(w, Dest::Fresh, BinOp::Add, Size::S64, factor.of, below);
    if !is_made(
        w.out,
        &w.t.values,
        moved,
        BinOp::Add,
        Size::S64,
        factor.of,
        below,
    ) {
        return test;
    }
    let most = (half + 1) / times.by + half / times.by;
    bounded(sides.differs, part.w, moved, most)
}
