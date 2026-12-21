// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a round does with what its walk has laid bare: chains of tests in the first, ladders in the
//! next.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::Scratch;
use crate::branches::merges::Parting;
use crate::stages::carrying::raise_flagged;
use crate::steps::keep::Stopped;
use crate::steps::ladders;
use crate::steps::numbering::{build_ssa, number_values};
use crate::steps::rebuilding::build_and_walk;
use crate::steps::reshaping::{insert_merges, part_merges};
use crate::steps::tidying::tidy_graph;
use crate::walk::deciding::lookup::{chain, uses};
use crate::walk::state::Stage;
use equation_func::Tables as Equations;
use mid::Func;

/// One round has threaded the flags that stand between the rungs of a ladder.
const LADDER_ROUND: u32 = 1;

pub fn after_walk(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
    rounds: u32,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    if rounds == 0 {
        let looked_up = look_up(f, spare, s, eq);
        s.lookup.was_tried = true;
        looked_up?;
        return raise_flagged(f, spare, s, eq);
    }
    if rounds == LADDER_ROUND {
        return ladders::climb(f, spare, s, eq);
    }
    Ok(())
}

/// A tidying drops one level of tests whose arms are empty, so a chain takes one for each level.
const MAX_TIDYINGS: u32 = 32;

/// Computes what chains of tests pick, which the first walk has laid bare, and drops the tests.
pub fn look_up(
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
    if s.lookup.was_tried {
        return Ok(());
    }
    if !chain::is_likely(f, &s.analyses.graph) && !uses::is_likely(f, &s.analyses, &s.roles) {
        return Ok(());
    }
    merge_arms(f, spare, s, eq)?;
    walk_for_hints(f, spare, s);
    if s.lookup.nhints == 0 {
        return Ok(());
    }
    part_merges(f, spare, s, Parting::Tested);
    drop_levels(f, spare, s);
    build_and_walk(f, spare, s, eq)
}

fn merge_arms(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × StateOk eq.new.state × Fresh f.new s.new }
{
    if !insert_merges(f, spare, s) {
        return Ok(());
    }
    build_ssa(f, spare, s, eq)
}

fn walk_for_hints(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    s.lookup.is_wanted = true;
    number_values(f, spare, s, Stage::Early);
    s.lookup.is_wanted = false;
}

fn drop_levels(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    for counter in 0..MAX_TIDYINGS {
        let blocks = f.nblocks;
        tidy_graph(f, spare, s);
        if f.nblocks == blocks {
            return;
        }
    }
}
