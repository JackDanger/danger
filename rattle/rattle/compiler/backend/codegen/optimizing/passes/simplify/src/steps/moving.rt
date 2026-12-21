// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps that move lines between blocks.

ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::branches::copies;
use crate::motion::carried::Carrying;
use crate::motion::versions::loops::Wanted;
use crate::motion::versions::{abreast, early, loops};
use crate::motion::{carried, hoist, paces};
use crate::sink::packs::counts;
use crate::steps::keep::{
    is_ssa, keep_if_carried, keep_if_hoisted, keep_if_packed, keep_if_reshaped, keep_if_sunk,
    keep_if_versioned, is_ssa_so_far,
};
use crate::steps::start_copy;
use crate::steps::tidying::tidy_graph;
use crate::unroll::measure::note_writers;
use crate::{Scratch, edit, sink};
use mid::Func;

/// Moves loads of that kind to the edges into their blocks, so that the walk can forward what a way
/// in holds. Returns whether it planned one.
pub fn carry_loads(f: &mut Func, spare: &mut Func, s: &mut Scratch, kind: Carrying) -> bool
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    if s.stopped {
        return false;
    }
    if !copies::finds_load(f, &s.analyses, kind) {
        return false;
    }
    s.plans.clear(f.nblocks);
    start_copy(f, spare, s);
    if !copies::plan_loads(f, spare, &mut s.origins, &s.analyses, &mut s.plans, kind) {
        return false;
    }
    let blocks = f.nblocks;
    keep_if_reshaped(f, spare, s);
    move_planned(f, spare, s, blocks);
    tidy_graph(f, spare, s);
    true
}

/// Moves the planned loads, if the blocks for them were kept.
fn move_planned(f: &mut Func, spare: &mut Func, s: &mut Scratch, blocks: usize)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if f.nblocks == blocks {
        return;
    }
    s.plans.clear_from(blocks, f.nblocks);
    start_copy(f, spare, s);
    carried::move_loads(spare, &mut s.plans);
    keep_if_carried(f, spare, s);
}

/// Gives loops a second version of the wanted kind. Returns whether it wrote one: the function is
/// then no longer in SSA form.
pub fn write_versions(f: &mut Func, spare: &mut Func, s: &mut Scratch, wanted: Wanted) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !loops::finds(f, &s.analyses, wanted) {
        return false;
    }
    if s.stopped {
        return false;
    }
    edit::copy(f, spare);
    loops::write(f, spare, &s.analyses, &mut s.versions, wanted);
    if spare.nblocks == f.nblocks {
        return false;
    }
    keep_if_versioned(f, spare, s);
    s.analyses.update(f);
    true
}

/// The same, for loops whose last value is kept.
pub fn copy_last_turns(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    write_versions(f, spare, s, Wanted::Lanes)
}

/// Lets a counter read another that runs alike. Returns whether it may have changed `f`.
pub fn join_twins(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !s.analyses.has_loop() {
        return false;
    }
    note_writers(f, &mut s.unroll);
    if s.stopped {
        return false;
    }
    let search = abreast::Search {
        f,
        a: &s.analyses,
        roles: &s.roles,
        writers: &s.unroll,
    };
    if !abreast::finds(&search) {
        return false;
    }
    edit::copy(f, spare);
    if !abreast::write(&search, spare, &mut s.versions) {
        return false;
    }
    keep_if_versioned(f, spare, s);
    s.analyses.update(f);
    true
}

/// Loads before a branch what an arm reads of a word that was met before the loop. Returns whether
/// it may have changed `f`, which is then no longer in SSA form.
pub fn load_early(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    let search = abreast::Search {
        f,
        a: &s.analyses,
        roles: &s.roles,
        writers: &s.unroll,
    };
    let found = early::find(&search);
    if found.is_empty() {
        return false;
    }
    if s.stopped {
        return false;
    }
    let search = abreast::Search {
        f,
        a: &s.analyses,
        roles: &s.roles,
        writers: &s.unroll,
    };
    edit::copy(f, spare);
    if !found.write(&search, spare, &mut s.versions) {
        return false;
    }
    keep_if_versioned(f, spare, s);
    s.analyses.update(f);
    true
}

/// After `join_twins`, puts the lines of each head in the order of SSA form.
pub fn order_heads(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !s.stopped {
        edit::copy(f, spare);
        abreast::reads_first(f, spare, &s.analyses, &s.roles, &mut s.packs.from);
        keep_if_packed(f, spare, s);
    }
}

/// Comes before the search for short copies and fills.
pub fn lower_counts(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !counts::has_one(f) {
        return;
    }
    if !s.stopped {
        edit::replace_with(spare, f);
        counts::step_late(f, spare, &mut s.packs.from);
        keep_if_packed(f, spare, s);
    }
}

pub fn raise_steps(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if let Some(plan) = paces::search(f, &s.analyses, &mut s.unroll) {
        if is_ssa_so_far(f, s) {
            plan.write(f, spare, &s.roles);
            keep_if_hoisted(f, spare, s);
        }
    }
}

pub fn hoist_invariants(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !s.analyses.has_loop() || s.stopped {
        s.hoist.homed = 0;
        return;
    }
    if hoist::hoist(f, spare, &s.analyses, &s.roles, &mut s.hoist) && is_ssa(f, s) {
        keep_if_hoisted(f, spare, s);
    }
}

/// A round that fills its plan may leave lines for the next.
const MAX_SINKINGS: usize = 32;

/// Each round checks all rows against its plan, so a function of more rows than this gets fewer.
const ROWS_FOR_ALL_SINKINGS: usize = 8192;

fn sinkings(f: &Func) -> usize {
    let share = MAX_SINKINGS * ROWS_FOR_ALL_SINKINGS / f.ninsts.max(ROWS_FOR_ALL_SINKINGS);
    share.max(2)
}

pub fn sink_lines(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return;
    }
    for counter in 0..sinkings(f) {
        let moved = sink::sink(f, spare, &s.analyses, &s.roles, &mut s.sink);
        if moved > 0 {
            keep_if_sunk(f, spare, s);
        }
        if moved < sink::LINES {
            return;
        }
    }
}

/// Comes after the steps that need SSA form, and runs only on that form.
pub fn delay_lines(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return;
    }
    s.sink.delay.next = 0;
    for counter in 0..sinkings(f) {
        let t = &mut s.sink;
        if sink::delay::delay(f, spare, &s.analyses, &mut t.delay, &mut t.plan) {
            keep_if_sunk(f, spare, s);
        }
        if s.sink.plan.len < sink::LINES {
            return;
        }
    }
}

/// Comes after the steps that need SSA form.
pub fn sink_steps(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if s.stopped {
        return;
    }
    if !s.analyses.has_loop() {
        return;
    }
    let t = &mut s.sink;
    if sink::steps::sink(f, spare, &s.analyses, &s.roles, &mut t.steps, &mut t.plan) {
        keep_if_sunk(f, spare, s);
    }
}
