// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stage that unrolls early, and joins the blocks that it copies, so that later steps see the
//! stores of an array's elements side by side, and `vector` sees a chain of blocks as one.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::Scratch;
use crate::stages::widening::unroll_fully;
use crate::steps::keep::Stopped;
use crate::steps::moving::hoist_invariants;
use crate::steps::numbering::number_with_ranges;
use crate::steps::rebuilding::walk_with_preheaders;
use crate::unroll::chains::has_chained_loop;
use crate::unroll::counted::Unrolling;
use crate::unroll::unroll;
use crate::values::ranges::Phis;
use crate::walk::state::Stage;
use equation_func::Tables as Equations;
use mid::Func;

pub fn unroll_early(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    unroll_fully(f, spare, s, eq, Unrolling::Early)?;
    unroll_periods(f, spare, s, eq)?;
    if s.unroll.grown == 0 || !has_chained_loop(f, &s.analyses) {
        return Ok(());
    }
    walk_with_preheaders(f, spare, s, eq)
}

/// The first walk adds up the steps of a round, and the second finds that each round starts at the
/// table's start.
fn unroll_periods(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    if !unroll(f, spare, s, Unrolling::Periods) {
        return Ok(());
    }
    walk_with_preheaders(f, spare, s, eq)?;
    number_with_ranges(f, spare, s, Stage::Early, Phis::New);
    hoist_invariants(f, spare, s);
    Ok(())
}
