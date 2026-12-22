// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ladders of tests become switches.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, ScratchSized, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::Scratch;
use crate::branches::ladders;
use crate::branches::ladders::Joining;
use crate::steps::keep::{Stopped};
use crate::steps::moving::sink_lines;
use crate::steps::rebuilding::tidy_and_walk;
use crate::steps::tidying::{sweep_dead, tidy_graph};
use crate::walk::state::Stage;
use equation_func::Tables as Equations;
use mid::Func;

/// Joins the rungs, if a step may still run. Returns whether it joined any.
fn join_rungs(f: &mut Func, s: &mut Scratch, when: Joining) -> bool
    requires { Good f.old × ScratchSized s.old × Fresh f.old s.old }
    ensures { Kept_ f.old f.new × ScratchSized s.new × (result ≡ false → Fresh f.new s.new) }
{
    if !s.stopped {
        ladders::join_all(f, &s.analyses.graph, when)
    } else {
        false
    }
}

/// Empties the rungs, and joins them. The first walk decides the ways back to the ladder, and the
/// second sees the blocks joined. With nothing joined one walk is enough: what comes after asks for
/// one of the graph as it stands.
pub fn climb(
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
    if !ladders::is_likely(f, &s.analyses.graph) {
        return Ok(());
    }
    sweep_dead(f, s, Stage::Early);
    sink_lines(f, spare, s);
    tidy_graph(f, spare, s);
    let joined = join_rungs(f, s, Joining::Early);
    tidy_and_walk(f, spare, s, eq)?;
    if !joined {
        return Ok(());
    }
    tidy_and_walk(f, spare, s, eq)
}

/// Joins the short ladders that are left when no walk follows.
pub fn join_late(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    if join_rungs(f, s, Joining::Late) {
        tidy_graph(f, spare, s);
    }
}
