// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shifts by a count in a register.

ghost { from Rattle.machine.specs.Sizes use size, width };
ghost { from Rattle.mid.specs.Ops use bin };
ghost { from Rattle.mid.types use BinOp };
ghost { from Rattle.vector.specs.Lanes.Flags use SignHeld };
ghost { from Rattle.vector.specs.Groups use Held as Owned, ShiftPair, group_of };
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, Stays, scene_of, turns, value_of };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Widths use bits };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::body::Body;
use crate::groups::{Group, each, is_wider, vector};
use crate::roles::Role;
use crate::widths::signed::signed_fit;
use machine::{Size, Width};
use mid::{BinOp, Operand, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg};
use support::word;

/// Whether the lanes of `w` shift as the number of the width `whole` does, given whether they hold
/// it whole, and whether with its sign.
fn shifts_in_lanes(op: BinOp, w: Width, whole: Width, fits: bool, signs: bool) -> bool
    ensures {
        result ≡ true
        → (op ≡ BinOp.Shl)
          ⊎ ((w ≡ whole)
              ⊎ (((op ≡ BinOp.Shr) × (fits ≡ true)) ⊎ ((op ≡ BinOp.Sar) × (signs ≡ true))))
    }
{
    if op == BinOp::Shl {
        return true;
    }
    if w == whole {
        return true;
    }
    if op == BinOp::Shr {
        return fits;
    }
    if op == BinOp::Sar {
        return signs;
    }
    false
}

fn holds_sign(b: &Body, s: Size, a: Operand, w: Width) -> bool
    requires { Set b.now }
    ensures { result ≡ true → SignHeld (scene_of b.now) s a w }
{
    let holds = signed_fit(b.f, b.t, &b.p.bounds, word::width_of(s), a, a);
    !is_wider(holds, w)
}

/// A shift by a register: by a count in each lane, or by one count that the loop keeps. Lanes of 16
/// bits take several lines for a count in each.
pub fn by_register(
    b: &mut Body,
    op: BinOp,
    lane: VectorOp,
    word: VectorOp,
    s: Size,
    lhs: Operand,
    rhs: Operand,
    w: Width,
) -> Group
    requires {
        Set b.old × ShiftPair op lane word × (b.old.e.ok ≡ true → bits (width w) ≤ bits (size s))
    }
    ensures {
        Owned b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ lhs
          → Stays σ μ ρ rhs
          → Carries (turns σ) ρ' (group_of result) (λ j.
            bin op
              (size s)
              (cut (size s) (value_of σ μ lhs j))
              (cut (size s) (value_of σ μ rhs j))))
    }
{
    let whole = word::width_of(s);
    let fits = b.most(lhs) <= word::mask(w);
    let signs = holds_sign(b, s, lhs, w);
    b.e.need(shifts_in_lanes(op, w, whole, fits, signs));
    let most = word::bits(whole) as u64 - 1;
    if w == Width::W16 || !lanes::has(b.e.set, vector(lane), w) {
        if let Role::Step {
            start: Operand::Reg { reg: count },
            by: 0,
        } = b.p.roles.role(b.f, b.t, rhs)
        {
            let cut = b.e.scalar(BinOp::And, count, imm(most));
            let spread = b.e.splat(reg(cut), Width::W64);
            let a = b.value(lhs, w);
            return b.e.shift_all(word, a.w, a, spread.word(0));
        }
    }
    let a = b.value(lhs, w);
    // Lanes of 64 bits that end as narrow ones cost more to pack than the shift saves.
    b.e.need(w != Width::W64 || !is_wider(Width::W32, b.p.widths.narrowest));
    let by = b.value(rhs, w);
    let counts = b.e.with(each(BinOp::And), by, most);
    b.e.wordwise(vector(lane), a, counts)
}
