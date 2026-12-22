// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stage that parts, nests and peels loops.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Ready as Ready_, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::stages::threading::{check_first, thread_jumps};
use crate::stages::widening::settle_counters;
use crate::steps::keep::{Stopped, is_still_ssa};
use crate::steps::numbering::number_with_ranges;
use crate::steps::rebuilding::{build_and_walk, tidy_and_walk};
use crate::steps::{numbering, reshaping};
use crate::values::ranges::Phis;
use crate::walk::state::Stage;
use crate::{Scratch, unroll};
use equation_func::Tables as Equations;
use mid::Func;

/// Gives each state of an iterator a loop of its own.
pub fn shape_loops(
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
    drop_dead_states(f, spare, s, eq)?;
    split_by_states(f, spare, s, eq)?;
    peel_and_split(f, spare, s, eq)?;
    check_first(f, spare, s, eq)?;
    nest_latches(f, spare, s, eq)
}

/// Drops the code for a state that a loop never enters, as the back end of a `flatten` that is read
/// from the front.
fn drop_dead_states(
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
    let blocks = f.nblocks;
    numbering::fold_constant_phis(f, spare, s);
    if s.stopped {
        return Err(Stopped);
    }
    // A tidying may renumber the blocks and keep their count.
    if f.nblocks == blocks && is_still_ssa(f, s) {
        return Ok(());
    }
    thread_jumps(f, spare, s, eq)
}

/// Twice, for an adapter inside another.
fn split_by_states(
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
    for counter in 0..2u32 {
        if !reshaping::split_states(f, spare, s) {
            return Ok(());
        }
        tidy_and_walk(f, spare, s, eq)?;
        numbering::fold_constant_phis(f, spare, s);
        thread_jumps(f, spare, s, eq)?;
    }
    Ok(())
}

/// Makes an inner loop of a way round that steps a counter.
fn nest_latches(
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
    if !reshaping::part_latches(f, spare, s) {
        return Ok(());
    }
    build_and_walk(f, spare, s, eq)
}

/// A first turn may settle the state of an outer adapter, behind which another shows.
fn peel_and_split(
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
    let blocks = f.nblocks;
    peel_first_turns(f, spare, s, eq)?;
    if f.nblocks == blocks {
        return Ok(());
    }
    split_by_states(f, spare, s, eq)
}

/// Peels twice, because a loop over an iterator adapter inside another needs two first turns before
/// its tests are decided.
fn peel_first_turns(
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
    show_counters(f, spare, s, eq)?;
    let blocks = f.nblocks;
    peel_once(f, spare, s, eq)?;
    if f.nblocks == blocks {
        return Ok(());
    }
    peel_once(f, spare, s, eq)
}

/// A counter is seen not to wrap once it is one with the counter that ends its loop, and lies in a
/// whole word.
fn show_counters(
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
    if !reshaping::hides_counters(f, s) {
        return Ok(());
    }
    tidy_and_walk(f, spare, s, eq)?;
    settle_counters(f, spare, s);
    Ok(())
}

/// Peels first turns and walks twice: the second walk is told what the first found of the phis, so
/// it decides the tests.
fn peel_once(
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
    if !reshaping::peel_loops(f, spare, s) {
        return Ok(());
    }
    tidy_and_walk(f, spare, s, eq)?;
    number_with_ranges(f, spare, s, Stage::Early, Phis::Peeled);
    thread_jumps(f, spare, s, eq)
}

/// Which phis the last walk meets. No walk has seen those of the SSA form that unrolling builds, or
/// of a function that went back.
pub fn phis_left(unrolled: &unroll::counted::Tables, went_back: bool) -> Phis {
    if unrolled.nplans == 0 && !went_back {
        Phis::Walked
    } else {
        Phis::New
    }
}
