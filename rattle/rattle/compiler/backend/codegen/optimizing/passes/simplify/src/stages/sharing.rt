// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stage in which narrow numbers that go through like lines come to share words.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, SavedSized, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::Scratch;
use crate::sink::merged;
use crate::sink::packs::late::Late;
use crate::sink::packs::{handing, late};
use crate::stages::holding::hold_loops;
use crate::steps::keep::{Stopped, keep_if_merged, keep_if_packed};
use crate::steps::moving::hoist_invariants;
use crate::steps::numbering::number_with_ranges;
use crate::steps::rebuilding::build_with_preheaders;
use crate::steps::tidying::{merge_stores, sweep_dead};
use crate::steps::vectors::{Saved, join_blocks, keep_in_lanes};
use crate::values::ranges::Phis;
use crate::walk::state::Stage;
use equation_func::Tables as Equations;
use mid::Func;
use mid_func::lanes;

pub fn delay_stores(f: &mut Func, spare: &mut Func, s: &mut Scratch, which: Late)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return;
    }
    if late::delay_stores(f, spare, &mut s.packs, which) {
        keep_if_packed(f, spare, s);
    }
}

pub fn order_copies(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return;
    }
    if !handing::some_out_of_order(f, &s.analyses.graph) {
        return;
    }
    handing::order(f, spare, &s.analyses.graph, &mut s.packs);
    keep_if_packed(f, spare, s);
}

/// Like lines are found within a block, and past no store.
fn bring_together(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    join_blocks(f, spare, s);
    sweep_dead(f, s, Stage::Last);
    let late = if merged::rows::has_row(f) {
        Late::Updates
    } else {
        Late::Narrow
    };
    delay_stores(f, spare, s, late);
}

/// Returns whether lines on words were added. The function is then no longer in SSA form.
fn add_words(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return false;
    }
    if !merged::merge(f, spare, &s.analyses, &s.walk.lanes, &mut s.merged) {
        return false;
    }
    keep_if_merged(f, spare, s)
}

/// Drops the lines that the words replace.
fn clear_up(f: &mut Func, spare: &mut Func, s: &mut Scratch, stage: Stage)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    number_with_ranges(f, spare, s, stage, Phis::New);
    merge_stores(f, s);
    sweep_dead(f, s, stage);
    keep_in_lanes(f, spare, s);
    hoist_invariants(f, spare, s);
    sweep_dead(f, s, stage);
}

/// Returns whether numbers share words, and the function is in SSA form again.
fn merge_numbers(f: &mut Func, spare: &mut Func, s: &mut Scratch, eq: &mut Equations) -> bool
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × (T result → Analyzed s.new.analyses f.new)
    }
{
    bring_together(f, spare, s);
    if !add_words(f, spare, s) {
        return false;
    }
    let Ok(()) = build_with_preheaders(f, spare, s, eq) else {
        return false;
    };
    clear_up(f, spare, s, Stage::Last);
    !s.stopped
}

/// Pairs of `f32` share words before `vector` runs, which takes a pair for one lane.
fn share_pairs(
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
    if !merged::stores_pairs(f) {
        return Ok(());
    }
    if !add_words(f, spare, s) {
        return Ok(());
    }
    build_with_preheaders(f, spare, s, eq)?;
    clear_up(f, spare, s, Stage::Early);
    Ok(())
}

fn add_lows(f: &mut Func, spare: &mut Func, s: &mut Scratch, from: usize) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return false;
    }
    if !merged::lows::uncut(f, spare, &mut s.merged, from) {
        return false;
    }
    keep_if_merged(f, spare, s)
}

const MOST_LOW_SEARCHES: u32 = 32;

fn add_all_lows(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    let (mut from, mut any) = (0, false);
    for _search in 0..MOST_LOW_SEARCHES {
        if from >= f.nblocks {
            break;
        }
        any |= add_lows(f, spare, s, from);
        from = s.merged.seeded;
    }
    any
}

/// Narrow sums and counters get words that are not cut, before `vector` runs.
fn uncut_sums(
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
    if !merged::lows::some_are_cut(f) {
        return Ok(());
    }
    if !add_all_lows(f, spare, s) {
        return Ok(());
    }
    build_with_preheaders(f, spare, s, eq)?;
    clear_up(f, spare, s, Stage::Early);
    Ok(())
}

/// What comes before `vector`.
pub fn share_early(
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
    share_pairs(f, spare, s, eq)?;
    uncut_sums(f, spare, s, eq)
}

/// Cells that were too many for general registers may fit as words.
fn hold_words(f: &mut Func, spare: &mut Func, back: &mut Saved, s: &mut Scratch, eq: &mut Equations)
    requires {
        Ready_ f.old spare.old s.old
        × StateOk eq.old.state
        × Analyzed s.old.analyses f.old
        × SavedSized back.old
    }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Analyzed s.new.analyses f.new
        × SavedSized back.new
    }
{
    if !vector::may_hold(f) {
        return;
    }
    if !merged::stores_are_in_lanes(f) {
        return;
    }
    hold_loops(f, spare, back, s, eq, true);
    clear_up(f, spare, s, Stage::Last);
}

/// Where no numbers come to share a word, the function has the lines and roles that it had.
/// Returns whether some were left for want of room.
fn share_once(
    f: &mut Func,
    spare: &mut Func,
    back: &mut Saved,
    s: &mut Scratch,
    eq: &mut Equations,
    vectorizes: bool,
) -> bool
    requires {
        Ready_ f.old spare.old s.old
        × StateOk eq.old.state
        × Analyzed s.old.analyses f.old
        × SavedSized back.old
    }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Analyzed s.new.analyses f.new
        × SavedSized back.new
    }
{
    if !vectorizes | s.stopped
        || lanes::is_empty(&s.walk.lanes)
        || !merged::may_share(f, &s.analyses)
    {
        return false;
    }
    back.save(f, s);
    let outcome = s.outcome;
    if !merge_numbers(f, spare, s, eq) {
        back.go_back(f, s, outcome);
        return false;
    }
    hold_words(f, spare, back, s, eq);
    s.merged.left_some
}

const MOST_SEARCHES: u32 = 8;

pub fn share_words(
    f: &mut Func,
    spare: &mut Func,
    back: &mut Saved,
    s: &mut Scratch,
    eq: &mut Equations,
    vectorizes: bool,
)
    requires {
        Ready_ f.old spare.old s.old
        × StateOk eq.old.state
        × Analyzed s.old.analyses f.old
        × SavedSized back.old
    }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Analyzed s.new.analyses f.new
        × SavedSized back.new
    }
{
    for _search in 0..MOST_SEARCHES {
        if !share_once(f, spare, back, s, eq, vectorizes) {
            return;
        }
    }
}
