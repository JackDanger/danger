// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stages on loops, each of which the function can do without.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.simplify.specs.Bounds.Lent use Ready as Ready_, SavedSized, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::stages::shaping::shape_loops;
use crate::stages::widening::{
    fuse_loops, prepare_loops, rotate_and_hoist, unroll_fully, unroll_partly, widen_and_lap,
};
use crate::steps::keep::Stopped;
use crate::steps::moving::hoist_invariants;
use crate::steps::numbering::number_values;
use crate::steps::vectors::Saved;
use crate::stages::early::unroll_early;
use crate::walk::state::Stage;
use crate::{Effort, Scratch};
use equation_func::Tables as Equations;
use mid::Func;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Optional {
    Shape,
    Rotate,
    Prepare,
    UnrollEarly,
    Fuse,
    Widen,
    UnrollAgain,
    UnrollPartly,
}

fn is_wanted(stage: Optional, s: &Scratch, effort: Effort) -> bool
    requires { Linked s.now.analyses.graph }
{
    match stage {
        Optional::Shape => effort.unrolls && s.analyses.has_loop(),
        Optional::Rotate => true,
        Optional::Widen => effort.vectorizes,
        Optional::UnrollAgain => effort.unrolls & (s.unroll.waited | s.unroll.widened),
        Optional::Prepare | Optional::UnrollEarly | Optional::Fuse | Optional::UnrollPartly => {
            effort.unrolls
        }
    }
}

fn run(
    stage: Optional,
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
    effort: Effort,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    let again = s.unroll.after_vector();
    match stage {
        Optional::Shape => shape_loops(f, spare, s, eq),
        Optional::Rotate => rotate_and_hoist(f, spare, s, eq, effort),
        Optional::Prepare => prepare_loops(f, spare, s, eq, effort),
        Optional::UnrollEarly => unroll_early(f, spare, s, eq),
        Optional::Fuse => fuse_loops(f, spare, s, eq),
        Optional::Widen => widen_and_lap(f, spare, s, eq),
        Optional::UnrollAgain => unroll_fully(f, spare, s, eq, again),
        Optional::UnrollPartly => unroll_partly(f, spare, s, eq),
    }
}

/// If a step of the stage stops the pass, the function goes back to what it was, and a walk and a
/// hoisting bring the tables up to date.
pub fn attempt(
    stage: Optional,
    f: &mut Func,
    spare: &mut Func,
    back: &mut Saved,
    s: &mut Scratch,
    eq: &mut Equations,
    effort: Effort,
) -> Result<(), Stopped>
    requires {
        Ready_ f.old spare.old s.old
        × StateOk eq.old.state
        × Analyzed s.old.analyses f.old
        × SavedSized back.old
    }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
        × SavedSized back.new
    }
{
    if s.stopped {
        return Err(Stopped);
    }
    if !is_wanted(stage, s, effort) {
        return Ok(());
    }
    back.save(f, s);
    let outcome = s.outcome;
    let ran = run(stage, f, spare, s, eq, effort);
    if !s.stopped {
        return ran;
    }
    back.go_back(f, s, outcome);
    number_values(f, spare, s, Stage::Early);
    hoist_invariants(f, spare, s);
    Ok(())
}
