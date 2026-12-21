// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rounds that move loads to where the walk can use them.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, ScratchSized, Stays, Stepped
};
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::Scratch;
use crate::branches::copies;
use crate::diamonds::forks;
use crate::motion::carried::Carrying;
use crate::steps::keep::{Stopped, keep_if_carried};
use crate::steps::rebuilding::build_and_walk;
use crate::steps::round::end_unreached;
use crate::steps::still_loops::peel_still_loops;
use crate::steps::{moving, start_copy};
use equation_func::Tables as Equations;
use mid::Func;

/// Moves the loads of words that joins update to the ways in, and walks. Once the load at a loop's
/// head has become a move, no walk knows that memory holds its word, so this comes first.
fn carry_updates(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × StateOk eq.new.state × Fresh f.new s.new }
{
    if !moving::carry_loads(f, spare, s, Carrying::Updates) {
        return Ok(());
    }
    build_and_walk(f, spare, s, eq)
}

/// Carries updates and, if `peels`, peels, which may leave `f` out of SSA form.
pub fn carry_and_peel(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
    peels: bool,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × StateOk eq.new.state × Fresh f.new s.new }
{
    carry_updates(f, spare, s, eq)?;
    if peels {
        peel_still_loops(f, spare, s);
    }
    Ok(())
}

/// How many tests a load rises past.
const MAX_RUNGS: u32 = 4;

fn plan_common(f: &Func, s: &mut Scratch, with_flag: bool) -> bool
    requires { Good f.now × ScratchSized s.old × Analyzed s.old.analyses f.now }
    ensures { Stays s.old s.new }
{
    s.plans.clear(f.nblocks);
    forks::plan_common(f, &s.analyses, &mut s.plans, with_flag)
}

fn raise_common(f: &mut Func, spare: &mut Func, s: &mut Scratch, with_flag: bool)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    for counter in 0..MAX_RUNGS {
        s.analyses.update(f);
        if !plan_common(f, s, with_flag) {
            return;
        }
        start_copy(f, spare, s);
        forks::move_loads(f, spare, &mut s.plans);
        keep_if_carried(f, spare, s);
    }
}

/// Raises the loads that each way from a ladder of tests makes above the ladder, for the two items
/// that it may compare. Returns whether it moved one: the function is then no longer in SSA form.
pub fn raise_shared(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new × (result ≡ false → Analyzed s.new.analyses f.new)
    }
{
    let is_early = moving::load_early(f, spare, s);
    if !copies::finds_load(f, &s.analyses, Carrying::Shared) {
        return is_early;
    }
    moving::carry_loads(f, spare, s, Carrying::Shared);
    raise_common(f, spare, s, false);
    s.analyses.update(f);
    if moving::carry_loads(f, spare, s, Carrying::Shared) {
        raise_common(f, spare, s, false);
    }
    true
}

/// Raises the loads that both arms of a branch make where they hand on a flag, so that the branch
/// is flattened before it is threaded, and walks.
pub fn raise_flagged(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    if !plan_common(f, s, true) {
        return Ok(());
    }
    end_unreached(f, spare, s);
    raise_common(f, spare, s, true);
    s.analyses.update(f);
    build_and_walk(f, spare, s, eq)
}
