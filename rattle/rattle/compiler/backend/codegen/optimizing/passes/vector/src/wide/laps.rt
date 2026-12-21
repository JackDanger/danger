// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a wide loop counts its turns. One that laps takes every turn, and its last wide turn starts
//! early enough to end with the loop.

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.vector.specs.Sizes use RolesSized };
ghost { from Rattle.vector.specs.Turns.Bounds use Filled, Shapely };
ghost { from Rattle.vector.specs.View use Found };
ghost { from Rattle.vector.specs.Wide use Bumped, Laps, again_of, limit_of, mask_of };
ghost { from Rattle.vector_theory.specs.Guards use GivesFrom };
ghost { from RattleLemmas.Memory use update };

use crate::turn::Turn;
use crate::wide::{Wide, tests_bytes};
use crate::{Plan, Tables};
use expand::emit::{bin, bin_to, test};
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Cond, Func, Inst, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::word;

/// Counts a wide turn, and returns where the count would stand with no limit.
pub fn count_turn(out: &mut Func, w: Wide) -> Reg
    requires { Sized out.old × (Whole out.old → w.done.id < out.old.nregs) }
    ensures {
        Sized out.new
        × GivesFrom w.done.id out.old out.new (λ area ρ ρ'. Bumped w.laps w result ρ ρ')
        × (w.laps ≡ true → Whole out.new → out.old.nregs ≤ result.id)
    }
{
    let step = imm(word::mul(w.trip.turns as u64, w.trip.way));
    if !w.laps {
        bin_to(out, BinOp::Add, Size::S64, w.done, w.done, step);
        return w.done;
    }
    let next = bin(out, BinOp::Add, Size::S64, w.done, step);
    let pick = Inst::Select {
        test: test(Cond::Ult, next, reg(w.limit)),
        dst: w.done,
        yes: reg(next),
        no: reg(w.limit),
    };
    build::push(out, pick);
    next
}

/// The test that sends the loop round again.
pub fn goes_again(w: Wide, next: Reg) -> Test
    ensures { result ≡ again_of w.laps w next }
{
    if w.laps {
        test(Cond::Ult, next, reg(w.trip.all))
    } else {
        test(Cond::Ne, w.done, reg(w.limit))
    }
}

/// The mask that cuts all the turns to those that the wide loop takes.
pub fn mask(w: Wide) -> u64
    ensures { result ≡ mask_of w.laps w.trip.turns }
{
    if w.laps {
        u64::MAX
    } else {
        word::neg(w.trip.turns as u64)
    }
}

/// Sets `limit`: where the count ends or, in a loop that laps, where the last wide turn starts.
pub fn set_limit(out: &mut Func, w: Wide)
    requires { Sized out.old × (Whole out.old → w.done.id ≤ w.limit.id) }
    ensures {
        Sized out.new
        × GivesFrom w.done.id out.old out.new
            (λ area ρ ρ'. ρ' ≡ update ρ w.limit.id (limit_of w.laps w (ρ w.trip.all.id)))
    }
{
    if w.laps {
        bin_to(
            out,
            BinOp::Sub,
            Size::S64,
            w.limit,
            w.trip.all,
            imm(w.trip.turns as u64),
        );
    } else {
        bin_to(
            out,
            BinOp::Mul,
            Size::S64,
            w.limit,
            w.trip.all,
            imm(w.trip.way),
        );
    }
}

/// Whether the loop may lap, and nothing tells its length. It then gets a loop for long runs, which
/// can be unrolled, and in a later round one that laps.
pub fn is_open(f: &Func, t: &Turn, tables: &Tables, way: u64) -> bool
    requires {
        Found f.now t.now
        × Shapely tables.now.plan.bounds
        × Filled tables.now.plan.bounds f.now t.now
        × RolesSized tables.now.plan.roles
    }
{
    let is_unknown = way == 1 && tables.most.is_none();
    is_unknown && joins_tests(f, t.head.id as usize) && tests_bytes(f, t, &tables.plan)
}

/// Whether the last wide turn may start at a turn that has run, to end with the loop.
pub fn may_lap(f: &Func, t: &Turn, p: &Plan, way: u64, long: bool) -> bool
    requires {
        Found f.now t.now
        × Shapely p.now.bounds
        × Filled p.now.bounds f.now t.now
        × RolesSized p.now.roles
    }
    ensures { result ≡ true → Laps f.now t.now p.now way }
{
    if long || way != 1 {
        return false;
    }
    tests_bytes(f, t, p)
}

/// Whether the block looks like a turn that loads bytes, stores nothing and joins tests.
pub fn joins_tests(f: &Func, b: usize) -> bool {
    let insts = f.blocks[b % BLOCKS].insts;
    let lines = f.insts.iter().skip(insts.first as usize);
    let (mut loads, mut tests, mut joins) = (false, false, false);
    for line in lines.take(insts.len as usize) {
        match *line {
            Inst::Load { w, .. } => loads |= w == Width::W8,
            Inst::Set { .. } => tests = true,
            Inst::Bin { op, .. } => joins |= op == BinOp::And || op == BinOp::Or,
            Inst::Store { .. } => return false,
            _ => {}
        }
    }
    loads && tests && joins
}

pub fn some_join_tests(f: &Func) -> bool {
    (0..f.nblocks).any(|b| joins_tests(f, b))
}
