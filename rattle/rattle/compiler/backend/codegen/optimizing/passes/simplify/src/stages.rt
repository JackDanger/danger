// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of the stages.

pub mod carrying;
mod early;
mod holding;
mod lookups;
pub mod maps;
mod optional;
pub mod shaping;
pub mod sharing;
pub mod threading;
pub mod widening;

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost {
  from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, SavedSized, Stays, Stepped
};
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::branches::costly::Wanted;
use crate::branches::merges::Parting;
use crate::branches::{costly, merges, picks};
use crate::motion::carried::Carrying;
use crate::motion::twins;
use crate::steps::keep::Stopped;
use crate::steps::moving::hoist_invariants;
use crate::steps::numbering::number_with_ranges;
use crate::steps::rebuilding::{build_with_preheaders, tidy_and_walk};
use crate::steps::tidying::{merge_stores, sweep_last};
use crate::steps::vectors::Saved;
use crate::steps::{moving, reshaping, tidying};
use crate::values::ranges::Phis;
use crate::walk::state::Stage;
use crate::{Effort, Scratch, steps};
use equation_func::Tables as Equations;
use mid::Func;
use optional::{Optional, attempt};
use shaping::phis_left;
use sharing::{order_copies, share_words};
use threading::thread_jumps;
use widening::optimize_loops;

pub fn optimize(
    f: &mut Func,
    spare: &mut Func,
    back: &mut Saved,
    s: &mut Scratch,
    eq: &mut Equations,
    effort: Effort,
)
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × SavedSized back.old }
    ensures { Stepped f.old f.new spare.new s.new × StateOk eq.new.state × SavedSized back.new }
{
    // A stop leaves `f` as the last step that was kept made it.
    let _ = run_stages(f, spare, back, s, eq, effort);
    tidying::tidy_if_stopped(f, spare, s, effort);
}

fn run_stages(
    f: &mut Func,
    spare: &mut Func,
    back: &mut Saved,
    s: &mut Scratch,
    eq: &mut Equations,
    effort: Effort,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × SavedSized back.old }
    ensures { Stepped f.old f.new spare.new s.new × StateOk eq.new.state × SavedSized back.new }
{
    first_rounds(f, spare, s, eq)?;
    attempt(Optional::Shape, f, spare, back, s, eq, effort)?;
    optimize_loops(f, spare, back, s, eq, effort)?;
    let phis = phis_left(&s.unroll, s.went_back);
    walk_last(f, spare, s, phis);
    walk_again(f, spare, s, eq)?;
    steps::vectors::keep_in_lanes(f, spare, s);
    steps::reorder_chains(f, spare, s);
    hoist_invariants(f, spare, s);
    merge_twins(f, spare, s, phis);
    merge_stores(f, s);
    sweep_last(f, s);
    moving::sink_lines(f, spare, s);
    share_words(f, spare, back, s, eq, effort.vectorizes);
    steps::vectors::line_up(f, spare, s);
    steps::vectors::pack_doubles(f, spare, s);
    steps::pair_words(f, spare, s, &mut back.mates, eq);
    tidying::free_upper_halves(f, spare, s);
    moving::delay_lines(f, spare, s);
    order_copies(f, spare, s);
    moving::sink_steps(f, spare, s);
    steps::ends::join_ends(f, spare, s, eq);
    tidying::tidy_and_drop(f, spare, s, effort.parts_exits);
    Ok(())
}

/// The last walk loads parts of words on their own, which would hide that their stores join again.
fn walk_last(f: &mut Func, spare: &mut Func, s: &mut Scratch, phis: Phis)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    merge_stores(f, s);
    number_with_ranges(f, spare, s, Stage::Last, phis);
}

/// Only a walk makes one line of those that hoisting brought together.
fn merge_twins(f: &mut Func, spare: &mut Func, s: &mut Scratch, phis: Phis)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if twins::finds(f, &s.analyses) {
        number_with_ranges(f, spare, s, Stage::Last, phis);
    }
}

/// Whether the pass stops here, so that its caller can make tables before loops are reshaped.
fn waits_for_tables(f: &Func, s: &mut Scratch) -> bool
    ensures { Stays s.old s.new }
{
    s.found_tables = s.seeks_tables && picks::has_table(f);
    s.found_tables
}

/// Long divisions are parted before the first walk, which folds the divisions by a number. A
/// quotient and a remainder of the same numbers share their lines once the second branch is
/// threaded, which more rounds find.
fn part_and_thread(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    let long = costly::part(f, spare, s, Wanted::Long);
    thread_jumps(f, spare, s, eq)?;
    if long == 0 {
        return Ok(());
    }
    let spared = costly::part(f, spare, s, Wanted::Spared);
    if long == 1 && spared == 0 {
        return Ok(());
    }
    thread_jumps(f, spare, s, eq)
}

fn first_rounds(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    steps::part_switches(f, spare, s);
    part_and_thread(f, spare, s, eq)?;
    part_asked_twice(f, spare, s, eq)?;
    if waits_for_tables(f, s) {
        return Err(Stopped);
    }
    Ok(())
}

/// The first copies may stand in joins of their own.
fn part_asked_twice(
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
    if !merges::finds_asked(f, &s.analyses) {
        return Ok(());
    }
    for counter in 0..2 {
        part_asked(f, spare, s, eq)?;
    }
    thread_jumps(f, spare, s, eq)
}

fn part_asked(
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
    if !merges::finds_asked(f, &s.analyses) {
        return Ok(());
    }
    reshaping::part_merges(f, spare, s, Parting::Asked);
    tidy_and_walk(f, spare, s, eq)
}

/// The steps that want one more walk.
fn walk_again(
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
    walk_parted(f, spare, s, eq)?;
    steps::runs::test_ahead(f, spare, s, eq)
}

/// Parts short copies, moves the loads that they store to the ways into their joins, and walks.
fn walk_parted(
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
    if !reshaping::part_copies(f, spare, s) {
        return Ok(());
    }
    if !moving::carry_loads(f, spare, s, Carrying::Copies) {
        number_with_ranges(f, spare, s, Stage::Last, Phis::Walked);
        return Ok(());
    }
    build_with_preheaders(f, spare, s, eq)?;
    number_with_ranges(f, spare, s, Stage::Last, Phis::New);
    Ok(())
}
