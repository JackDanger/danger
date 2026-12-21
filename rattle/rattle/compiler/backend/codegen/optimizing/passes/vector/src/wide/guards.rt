// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tests before a wide loop, which show what the plan took for granted.

ghost { from Rattle.expand_theory.specs.Running use Begun };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost {
  from Rattle.vector.specs.Turns.Bounds use
    HandedSmall, ListedSmall, Shapely, Small, handed_at, listed_at
};
ghost { from Rattle.vector.specs.Turns.Roles use RolesOk, sum_at };
ghost { from Rattle.vector.specs.View use Found, len_of };
ghost { from Rattle.vector.specs.Wide use InRange, PicksTo, StartsTo };
ghost { from Rattle.vector_theory.specs.Guards use Guards };
ghost { from RattleLemmas.Widths use w64 };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::bounds::Bounds;
use crate::ranges::require;
use crate::roles::{Fold, Role, Roles};
use crate::sums::Held;
use crate::turn::Turn;
use crate::wide::Count;
use crate::widths::is_signed;
use expand::emit::{bin, into_new, test};
use ids::Label;
use machine::Size;
use mid::{BinOp, Cond, Func, Reg};
use mid_func::operand::{imm, reg};
use support::word;

fn require_most(out: &mut Func, block: Label, r: Reg, most: u64, head: Label) -> Label
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × (head.id < BLOCKS) }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id (λ area ρ ρ'. cut w64 (ρ r.id) ≤ most)
    }
{
    if most == u64::MAX {
        return block;
    }
    require(out, block, test(Cond::Ule, r, imm(most)), head)
}

/// The same of a register that may be of another class, which a move brings to a general one.
fn require_moved(out: &mut Func, block: Label, r: Reg, most: u64, head: Label) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × (Whole out.old → r.id < out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id (λ area ρ ρ'. cut w64 (ρ r.id) ≤ most)
    }
{
    if most == u64::MAX {
        return block;
    }
    let copy = into_new(out, reg(r));
    require(out, block, test(Cond::Ule, copy, imm(most)), head)
}

/// The tests on the registers that were taken to be small.
fn require_listed(b: &Bounds, out: &mut Func, block: Label, head: Label) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × Shapely b.now
        × (Whole out.old → (i : ℕ) → i < b.now.nlisted → listed_at b.now i < out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id (λ area ρ ρ'. ListedSmall b.now ρ)
    }
{
    let mut here = block;
    for k in 0..b.nlisted {
        here = require_most(out, here, b.listed[k], b.kept, head);
    }
    here
}

/// The tests on the first words of the registers that are handed on.
fn require_handed(b: &Bounds, out: &mut Func, block: Label, head: Label) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × Shapely b.now
        × (Whole out.old → (i : ℕ) → i < b.now.nhanded → (handed_at b.now i).phi.id < out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id (λ area ρ ρ'. HandedSmall b.now ρ)
    }
{
    let mut here = block;
    for k in 0..b.nhanded {
        here = require_moved(out, here, b.handed[k].phi, b.handed[k].most, head);
    }
    here
}

pub fn require_small(b: &Bounds, out: &mut Func, block: Label, head: Label) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × Shapely b.now
        × (Whole out.old
            → ((i : ℕ) → i < b.now.nlisted → listed_at b.now i < out.old.nregs)
              × ((i : ℕ) → i < b.now.nhanded → (handed_at b.now i).phi.id < out.old.nregs))
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id (λ area ρ ρ'. Small b.now ρ)
    }
{
    let here = require_listed(b, out, block, head);
    require_handed(b, out, here, head)
}

/// The tests that each register which steps starts one step before its next value.
pub fn require_starts(f: &Func, t: &Turn, r: &Roles, out: &mut Func, block: Label) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (t.now.head.id < BLOCKS)
        × Found f.now t.now
        × (Whole out.old → (f.now.nregs ≤ out.old.nregs) × RolesOk f.now t.now r.now out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id t.now.head.id
            (λ area ρ ρ'. StartsTo f.now t.now r.now (len_of f.now t.now) ρ)
    }
{
    let mut here = block;
    for row in 0..t.len() {
        if let Some(phi) = t.carried(f, row) {
            if let Role::Step { start, by } = r.role(f, t, reg(phi)) {
                let next = bin(out, BinOp::Add, Size::S64, phi, imm(by));
                here = require(out, here, test(Cond::Eq, next, start), t.head);
            }
        }
    }
    here
}

pub fn require_count(t: &Turn, r: &Roles, out: &mut Func, block: Label, c: Count) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (t.now.head.id < BLOCKS)
        × (Whole out.old → (c.first.id < out.old.nregs) × (c.end.id < out.old.nregs))
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id t.now.head.id
            (λ area ρ ρ'. InRange t.now r.now c out.old.nregs ρ)
    }
{
    let mut top = c.end;
    let mut low = c.first;
    if c.way != 1 {
        top = c.first;
        low = c.end;
    }
    let mut most = word::mask(t.w);
    if is_signed(t.cond) {
        most /= 2;
    } else if c.way == 1 {
        most = u64::MAX;
    }
    let mut here = require(out, block, test(Cond::Ule, low, reg(top)), t.head);
    here = require_most(out, here, top, most, t.head);
    if let Some(before) = r.narrow_start {
        here = require(out, here, test(Cond::Ult, before, reg(low)), t.head);
    }
    here
}

/// The tests that a sum which picks starts within its lanes.
pub fn require_picks(r: &Roles, held: &Held, out: &mut Func, block: Label, head: Label) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × (r.now.nsums ≤ 8)
        × (Whole out.old
            → (nth : ℕ) → nth < r.now.nsums
            → (sum_at r.now nth).phi.id < out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id
            (λ area ρ ρ'. PicksTo r.now held.now r.now.nsums ρ)
    }
{
    let mut here = block;
    for nth in 0..r.nsums {
        let sum = r.sums[nth];
        let fits = word::mask(held.lanes[nth].w);
        match sum.fold {
            Fold::Picks { .. } => here = require_most(out, here, sum.phi, fits, head),
            Fold::Latest => here = require_moved(out, here, sum.phi, fits, head),
            _ => {}
        }
    }
    here
}
