// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What brings a function back to SSA form after a step has reshaped it.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::Scratch;
use crate::steps::keep::Stopped;
use crate::steps::numbering::{build_ssa, number_values};
use crate::steps::reshaping::insert_preheaders;
use crate::steps::tidying::tidy_graph;
use crate::walk::state::Stage;
use equation_func::Tables as Equations;
use mid::Func;

/// SSA form and a walk.
pub fn build_and_walk(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Fresh f.old s.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    build_ssa(f, spare, s, eq)?;
    number_values(f, spare, s, Stage::Early);
    Ok(())
}

pub fn tidy_and_walk(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    tidy_graph(f, spare, s);
    build_and_walk(f, spare, s, eq)
}

/// A block before each loop, and SSA form.
pub fn build_with_preheaders(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Fresh f.old s.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    insert_preheaders(f, spare, s);
    build_ssa(f, spare, s, eq)
}

/// A tidying, a block before each loop, SSA form and a walk.
pub fn walk_with_preheaders(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    tidy_graph(f, spare, s);
    insert_preheaders(f, spare, s);
    build_and_walk(f, spare, s, eq)
}
