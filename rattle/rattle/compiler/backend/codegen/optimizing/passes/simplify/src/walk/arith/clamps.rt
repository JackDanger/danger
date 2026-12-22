// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a select's test says of its arms, as in a minimum or a clamp.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.types use Test-Type as Test };
ghost { from Rattle.simplify.specs.Rules.Clamps use ArmKnown };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost { from Rattle.walk_rules.specs.Lemmas.Transfer.Sound use Fits };
ghost { from Rattle.walk_rules.specs.Lemmas.Transfer.Tests use GivenLow };

use crate::values::known::Known;
use crate::values::{eval, known};
use crate::walk::tables::values::Values;
use machine::Width;
use mid::{Cond, Func, Operand};
use mid_func::operand::same;

/// What is known of `a`, which fits the width, where the condition holds of it and `b`.
fn refined(cond: Cond, w: Width, a: Known, b: Known) -> Known
    requires { Ordered (k_of a) × Ordered (k_of b) × Fits (width w) (k_of a) }
    ensures { GivenLow cond (width w) (k_of a) (k_of b) (k_of result) × Ordered (k_of result) }
{
    let low = known::low(w, b);
    let plain = known::unsigned_if_positive(cond, w, a, b);
    if eval::is_signed(plain) {
        return known::refine_signed(cond, w, a, b);
    }
    known::refine(plain, a, low)
}

/// What is known of the arm where the condition holds of the two.
pub fn where_held(
    _out: &Func,
    v: &Values,
    cond: Cond,
    w: Width,
    lhs: Operand,
    rhs: Operand,
    arm: Operand,
) -> Known
    requires { Readable_ _out.now v.now × Live _out.now lhs × Live _out.now rhs × Live _out.now arm }
    ensures { ArmKnown _out.now v.now (Test.Int cond w lhs rhs) arm result × Ordered (k_of result) }
{
    let k = v.known_of(arm);
    if !k.fits(w) {
        return k;
    }
    if same(arm, lhs) {
        return refined(cond, w, k, v.known_of(rhs));
    }
    if same(arm, rhs) {
        return refined(eval::swapped(cond), w, k, v.known_of(lhs));
    }
    k
}
