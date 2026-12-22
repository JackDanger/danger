// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sum's row that adds under a test, or picks by an order.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.types use Inst, Reg-Type as Reg, Test-Type as Test };
ghost { from Rattle.simplify_theory.specs.Uses use All, of_test };
ghost { from Rattle.vector.specs.Lanes.Asked use is_order, pick_of };
ghost { from Rattle.vector.specs.Groups use Held as Owned, Later, Shaped, Wrote, group_of };
ghost { from Rattle.vector.specs.Turns.Moment use Keeps, Pure, Set, Stays, scene_of, turns };
ghost {
  from Rattle.vector.specs.Sums use
    Chose, Counts, FitsLanes, Moved, SumsOk, TookIf, TookPick, Writes, nsums_of, sum_at, where_of
};
ghost { from Rattle.vector.specs.View use len_of, row_at };
ghost { from Rattle.vector.types use roles-Fold as Fold };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from Rattle.vector_theory.specs.Sums use Gathers, neutral };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::body::{Body, Mask};
use crate::groups::Group;
use crate::roles::Fold;
use crate::sums::{Held, is_fold, part_beside, take_group, totals};
use crate::widths;
use machine::Width;
use mid::{BinOp, Cond, Inst, Operand, Reg, Test};
use mid_func::operand::{reg, same, same_test};
use support::word;

/// Whether a part of 0 leaves the sum as it is.
fn passes_zero(op: BinOp) -> bool
    ensures { result ≡ true → Gathers op × (neutral op ≡ 0) }
{
    match op {
        BinOp::Add => true,
        BinOp::Or => true,
        BinOp::Xor => true,
        _ => false,
    }
}

/// The part of the sum's row `added` counts only where the test holds, or where it fails.
fn add_guarded(b: &mut Body, held: &Held, nth: usize, test: Test, added: usize, holds: bool)
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (nth < nsums_of b.old)
        × (added < len_of b.old.f.now b.old.t.now)
    }
    ensures { Moved b.old b.new held.now nth × TookIf b.old b.new held.now nth test added holds }
{
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = b.t.row(b.f, added)
    else {
        b.e.need(false);
        return;
    };
    let Some(w) = b.p.widths.of[added] else {
        b.e.need(false);
        return;
    };
    if !passes_zero(op) || !is_fold(b, nth, op, s) {
        b.e.need(false);
        return;
    }
    let part = part_beside(b, nth, lhs, rhs);
    let kept = only_where(b, test, holds, part, w);
    let most = b.most(part);
    take_group(b, held, nth, op, kept, most);
}

/// The part in each turn whose test comes out as `holds`, and else 0.
fn only_where(b: &mut Body, test: Test, holds: bool, part: Operand, w: Width) -> Group
    requires { Set b.old }
    ensures {
        Owned b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          All (Stays σ μ ρ) (of_test test [])
          → Stays σ μ ρ part
          → Carries (turns σ) ρ' (group_of result) (where_of σ μ test holds part))
    }
{
    let found = b.mask(test, w);
    let a = b.value(part, w);
    let mask = Mask {
        lanes: found.lanes,
        holds: found.holds == holds,
    };
    b.only_if(mask, a)
}

pub fn is_order(cond: Cond) -> bool
    ensures { result ≡ is_order cond }
{
    match cond {
        Cond::Eq | Cond::Ne => false,
        Cond::Ult | Cond::Ule | Cond::Ugt | Cond::Uge => true,
        Cond::Slt | Cond::Sle | Cond::Sgt | Cond::Sge => true,
    }
}

pub fn pick(b: &mut Body, order: Cond, first: bool, x: Group, y: Group) -> Group
    requires { Set b.old × Owned b.old.e x × Shaped b.old.e y x.w }
    ensures {
        Shaped b.new.e result x.w
        × Keeps b.old b.new
        × Wrote b.old.e b.new.e (λ φ ρ ρ'. (f g : ℕ → ℕ)
            → Carries b.old.e.turns ρ (group_of x) f
            → Carries b.old.e.turns ρ (group_of y) g
            → Carries b.old.e.turns ρ'
                (group_of result)
                (λ j. pick_of order first x.w (cut (width x.w) (f j)) (cut (width x.w) (g j))))
        × Later b.old.e b.new.e result
    }
{
    let mask = b.compare(order, x, y, widths::is_signed(order));
    if first {
        b.choose(mask, x, y)
    } else {
        b.choose(mask, y, x)
    }
}

/// The row that a guarded choice picks or passes over.
fn guarded_row(b: &Body, a: Operand) -> Option<usize>
    requires { Set b.now }
    ensures { (row : ℕ) → result ≡ Option.some row → Writes b.now row a }
{
    let Operand::Reg { reg: of } = b.t.origin(b.f, a) else {
        return None;
    };
    let row = b.t.writer(b.f, of)?;
    if b.p.roles.is_guarded[row] {
        Some(row)
    } else {
        None
    }
}

/// Whether the test puts the two values in this order, in lanes of the width.
fn is_pick(test: Test, yes: Operand, no: Operand, order: Cond, first: bool, w: Width) -> bool
    ensures { result ≡ true → test ≡ Test.Int order w (cond first yes no) (cond first no yes) }
{
    let lhs = if first { yes } else { no };
    let rhs = if first { no } else { yes };
    let asked = Test::Int {
        cond: order,
        w,
        lhs,
        rhs,
    };
    same_test(test, asked)
}

/// Whether the part is a register that the lanes hold.
fn fits_lanes(b: &Body, part: Operand, w: Width) -> bool
    requires { Set b.now }
    ensures { result ≡ true → FitsLanes b.now part w }
{
    match part {
        Operand::Reg { .. } => b.most(part) <= word::mask(w),
        Operand::Imm { .. } => false,
    }
}

fn add_picked(
    b: &mut Body,
    held: &Held,
    nth: usize,
    test: Test,
    yes: Operand,
    no: Operand,
    part: Operand,
)
    requires { Set b.old × SumsOk b.old held.now × (nth < nsums_of b.old) }
    ensures { Moved b.old b.new held.now nth × TookPick b.old b.new held.now nth test yes no part }
{
    let Fold::Picks { order, first } = b.p.roles.sums[nth].fold else {
        b.e.need(false);
        return;
    };
    let to = b.sums[nth];
    let fits = fits_lanes(b, part, to.w);
    b.e.need(fits && is_pick(test, yes, no, order, first, to.w));
    b.e.must_fill(to.w);
    let a = b.value(part, to.w);
    let picked = pick(b, order, first, to, a);
    b.sums[nth] = picked;
}

pub fn choose(
    b: &mut Body,
    held: &Held,
    row: usize,
    nth: usize,
    test: Test,
    yes: Operand,
    no: Operand,
)
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (row < len_of b.old.f.now b.old.t.now)
        × (nth < nsums_of b.old)
    }
    ensures { Moved b.old b.new held.now nth × Chose b.old b.new held.now row nth test yes no }
{
    let other = part_beside(b, nth, yes, no);
    match guarded_row(b, other) {
        Some(added) => add_guarded(b, held, nth, test, added, same(other, yes)),
        None => add_picked(b, held, nth, test, yes, no, other),
    }
}

/// The words of a sum by `Latest` take the last turns of `src`, which is its tip.
pub fn replace(b: &mut Body, held: &Held, row: usize, nth: usize, src: Operand)
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (nth < nsums_of b.old)
        × (row < len_of b.old.f.now b.old.t.now)
        × ((d : Reg) × (row_at b.old.f.now b.old.t.now row ≡ Inst.Move d src))
        × ((sum_at (scene_of b.old) nth).fold ≡ Fold.Latest)
    }
    ensures { Counts b.old b.new held.now }
{
    let w = held.lanes[nth].w;
    let tip = b.p.roles.sums[nth].tip;
    b.e.need(b.trip.way == 1 && same(b.t.origin(b.f, src), reg(tip)));
    let now = b.value(src, w);
    b.sums[nth] = totals::last(&mut b.e, now);
    b.tips[nth] = tip;
}
