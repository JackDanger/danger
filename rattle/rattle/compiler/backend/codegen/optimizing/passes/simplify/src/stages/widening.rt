// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stage that unrolls loops and makes them wide.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, SavedSized, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::branches::{costly, either};
use crate::motion::carried::Carrying;
use crate::motion::versions::loops::Wanted;
use crate::sink::packs::late;
use crate::sink::packs::late::Late;
use crate::stages::carrying::carry_and_peel;
use crate::stages::holding;
use crate::stages::maps::flatten_map_loops;
use crate::stages::optional::{Optional, attempt};
use crate::stages::sharing::{delay_stores, share_early};
use crate::steps::keep::{Stopped, note_size};
use crate::steps::moving::hoist_invariants;
use crate::steps::numbering::{build_ssa, number_values, number_with_ranges};
use crate::steps::rebuilding::{
    build_and_walk, build_with_preheaders, tidy_and_walk, walk_with_preheaders,
};
use crate::steps::reshaping::rotate_loops;
use crate::steps::round::flatten_unrolled;
use crate::steps::tidying::tidy_graph;
use crate::steps::vectors::Saved;
use crate::steps::{moving, numbering, reshaping, tidying};
use crate::unroll::counted::Unrolling;
use crate::unroll::unroll;
use crate::values::ranges::Phis;
use crate::walk::state::Stage;
use crate::{Effort, Scratch, steps};
use equation_func::Tables as Equations;
use mid::Func;

const BEFORE_HOLDING: [Optional; 6] = [
    Optional::Rotate,
    Optional::Prepare,
    Optional::UnrollEarly,
    Optional::Fuse,
    Optional::Widen,
    Optional::UnrollAgain,
];

pub fn optimize_loops(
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
    if !s.analyses.has_loop() {
        return Ok(());
    }
    note_size(f, s);
    for k in 0..BEFORE_HOLDING.len() {
        attempt(BEFORE_HOLDING[k], f, spare, back, s, eq, effort)?;
    }
    holding::hold_loops(f, spare, back, s, eq, effort.vectorizes);
    attempt(Optional::UnrollPartly, f, spare, back, s, eq, effort)
}

pub fn rotate_and_hoist(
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
    hold_bases(f, spare, s, eq, effort)?;
    moving::raise_steps(f, spare, s);
    numbering::settle_phis(f, spare, s);
    steps::drop_idle_loops(f, spare, s);
    carry_and_peel(f, spare, s, eq, effort.unrolls)?;
    steps::maps::find_maps(f, s, effort);
    rotate_loops(f, spare, s);
    tidy_graph(f, spare, s);
    moving::carry_loads(f, spare, s, Carrying::Turns);
    either::part(f, spare, s, either::Kind::Floats);
    build_with_preheaders(f, spare, s, eq)?;
    simplify_loops(f, spare, s, eq);
    settle_counters(f, spare, s);
    Ok(())
}

/// The test of a counter may stand at the head only now, as that of `..=` does after rotation.
pub fn settle_counters(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    join_counters(f, spare, s);
    numbering::widen_counters(f, spare, s);
}

fn join_counters(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if moving::join_twins(f, spare, s) {
        moving::order_heads(f, spare, s);
        number_values(f, spare, s, Stage::Early);
    }
}

pub fn simplify_loops(f: &mut Func, spare: &mut Func, s: &mut Scratch, eq: &mut Equations)
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Fresh f.old s.old }
    ensures {
        Stepped f.old f.new spare.new s.new × StateOk eq.new.state × Analyzed s.new.analyses f.new
    }
{
    number_with_ranges(f, spare, s, Stage::Early, Phis::New);
    numbering::drop_trivial_phis(f, spare, s, eq);
    hoist_invariants(f, spare, s);
}

/// Brings the function back to SSA form, and simplifies its loops.
pub fn settle_loops(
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
    build_with_preheaders(f, spare, s, eq)?;
    simplify_loops(f, spare, s, eq);
    Ok(())
}

fn version_loops(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
    wanted: Wanted,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    if !moving::write_versions(f, spare, s, wanted) {
        return Ok(());
    }
    settle_loops(f, spare, s, eq)
}

/// Comes before loads are carried, so that they find what lies behind a base at one address.
fn hold_bases(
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
    if !effort.unrolls {
        return Ok(());
    }
    version_loops(f, spare, s, eq, Wanted::Bases)
}

/// What must come before unrolling.
pub fn prepare_loops(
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
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    tidying::sweep_inner(f, s);
    let before = f.nblocks;
    version_loops(f, spare, s, eq, Wanted::Words)?;
    let had_none = f.nblocks == before;
    flatten_map_loops(f, spare, s, eq, effort)?;
    split_and_hold(f, spare, s, eq, had_none)?;
    limit_loops(f, spare, s, eq)?;
    moving::lower_counts(f, spare, s);
    copy_at_once(f, spare, s, eq)
}

fn limit_loops(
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
    if !reshaping::write_limits(f, spare, s) {
        return Ok(());
    }
    walk_with_preheaders(f, spare, s, eq)?;
    number_with_ranges(f, spare, s, Stage::Early, Phis::Walked);
    reshaping::rotate_tests(f, spare, s);
    walk_and_tidy(f, spare, s, eq)
}

/// Decides the tests that were copied, and joins what is left of each loop's blocks.
fn walk_and_tidy(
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
    tidy_and_walk(f, spare, s, eq)?;
    settle_loops(f, spare, s, eq)
}

/// In a function of more blocks, the loops that were split get no more copies.
const MAX_HELD_BLOCKS: usize = 1024;

/// An arm that ran on some turns runs on each once its loop is split, so that its words may be
/// held. Without `again` a loop has its second version, which would get a third.
fn split_and_hold(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
    again: bool,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    let whole = f.nblocks;
    split_loops(f, spare, s, eq)?;
    if !again || f.nblocks == whole || f.nblocks > MAX_HELD_BLOCKS {
        return Ok(());
    }
    version_loops(f, spare, s, eq, Wanted::Words)
}

/// Unswitches, decides the tests, and joins what is left of each loop's blocks.
pub fn split_loops(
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
    if !reshaping::unswitch_loops(f, spare, s) {
        return Ok(());
    }
    build_and_walk(f, spare, s, eq)?;
    settle_loops(f, spare, s, eq)
}

/// The walk decides the new tests that it can.
fn copy_at_once(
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
    if !steps::widen_copies(f, spare, s) {
        return Ok(());
    }
    walk_with_preheaders(f, spare, s, eq)
}

/// Unrolling a loop whole can leave the loop around it innermost, or make known the turns of one
/// inside it, so it is tried this many times.
pub const MAX_DEPTH: u32 = 3;

pub fn unroll_fully(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
    kind: Unrolling,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    let mut depth = 0;
    while depth < MAX_DEPTH {
        if !unroll(f, spare, s, kind) {
            return Ok(());
        }
        settle_copies(f, spare, s, eq)?;
        depth += 1;
    }
    Ok(())
}

/// The copies of a loop between two values lose their tests once the lower is seen not to wrap.
/// The loop round them may then hold its words.
fn settle_copies(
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
    build_and_walk(f, spare, s, eq)?;
    if !s.unroll.went_apart {
        return Ok(());
    }
    number_with_ranges(f, spare, s, Stage::Early, Phis::Walked);
    settle_loops(f, spare, s, eq)?;
    version_loops(f, spare, s, eq, Wanted::Words)
}

/// What follows the first whole unrolling.
pub fn fuse_loops(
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
    flatten_unrolled(f, spare, s, eq)?;
    steps::vectors::part_for_blanks(f, spare, s);
    if !steps::fuse_chains(f, spare, s) {
        return Ok(());
    }
    build_and_walk(f, spare, s, eq)?;
    numbering::drop_trivial_phis(f, spare, s, eq);
    Ok(())
}

/// Brings loads and stores into the forms that `vector` takes.
fn order_accesses(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    steps::vectors::join_bytes(f, spare, s);
    if late::some_load_late(f) {
        delay_stores(f, spare, s, Late::Fields);
    }
}

fn widen_loops(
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
    holding::sink_stores(f, spare, s, eq)?;
    order_accesses(f, spare, s);
    share_early(f, spare, s, eq)?;
    if !steps::vectors::vectorize(f, spare, s, false) {
        return Ok(());
    }
    steps::vectors::spell_products(f, spare, s);
    s.unroll.widened = true;
    walk_with_preheaders(f, spare, s, eq)
}

/// Loops that only test bytes get a second wide loop, for short runs.
fn lap_loops(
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
    if !steps::vectors::vectorize(f, spare, s, true) {
        return Ok(());
    }
    walk_with_preheaders(f, spare, s, eq)
}

pub fn widen_and_lap(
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
    widen_loops(f, spare, s, eq)?;
    lap_loops(f, spare, s, eq)
}

pub fn unroll_partly(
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
    part_halved(f, spare, s, eq)?;
    if !unroll(f, spare, s, Unrolling::Partial) {
        return Ok(());
    }
    build_ssa(f, spare, s, eq)
}

/// This waits for `vector`, which takes selects.
fn part_halved(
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
    if costly::part(f, spare, s, costly::Wanted::Halved) == 0 {
        return Ok(());
    }
    tidy_and_walk(f, spare, s, eq)
}
