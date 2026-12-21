// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps that build SSA form and number values.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, ScratchSized, Stays, Stepped
};
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::analyses::marks;
use crate::motion::{counters, still};
use crate::ssa::trivial;
use crate::steps::keep::{
    Stopped, is_ssa_so_far, is_whole, keep_if_renamed, keep_if_ssa, note_check, note_room,
};
use crate::steps::skipped::{Check, Room};
use crate::steps::tidying::{sweep_dead, tidy_graph};
use crate::values::ranges;
use crate::values::ranges::Phis;
use crate::walk::state::{Stage, Walked};
use crate::{Scratch, ssa, walk};
use equation_func::Tables as Equations;
use mid::{Func, REGS};

/// Returns whether the tables had room, and records it where they had none.
fn write_ssa(f: &Func, spare: &mut Func, s: &mut Scratch, eq: &mut Equations) -> bool
    requires {
        Good f.now
        × Sized spare.old
        × Analyzed s.old.analyses f.now
        × StateOk eq.old.state
        × ScratchSized s.old
    }
    ensures {
        Sized spare.new × StateOk eq.new.state × Analyzed s.new.analyses f.now × ScratchSized s.new
    }
{
    hooks::mid(f);
    let fits = ssa::build(f, spare, &mut s.analyses, &mut s.ssa, &mut s.roles, eq);
    let is_full = eq.entries.is_full();
    let table = full_table(spare, s, fits);
    note_room(s, fits & !is_full, table)
}

/// The table that had no room, if one had none. `fits` is what the build returned.
fn full_table(spare: &Func, s: &Scratch, fits: bool) -> Room {
    if fits {
        Room::Equations
    } else if s.analyses.live.entries.full {
        Room::Liveness
    } else if spare.full {
        Room::Function
    } else {
        Room::Ssa
    }
}

pub fn build_ssa(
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
    if s.stopped
        || !write_ssa(f, spare, s, eq)
        || !is_whole(spare, s)
        || !note_check(s, Check::Rename, check_rename::holds(f, spare, eq))
    {
        return Err(Stopped);
    }
    s.analyses.replace(f, spare);
    Ok(())
}

/// Drops the phis that a loop only hands round.
pub fn drop_trivial_phis(f: &mut Func, spare: &mut Func, s: &mut Scratch, eq: &mut Equations)
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new × StateOk eq.new.state × Analyzed s.new.analyses f.new
    }
{
    if s.stopped {
        return;
    }
    let renamed = trivial::drop_phis(f, spare, &mut s.analyses, &s.roles, &mut s.ssa, eq);
    keep_if_renamed(f, spare, s, eq, renamed);
}

/// Numbers values, and again with no claim on memory if the walk gave up.
pub fn number_values(f: &mut Func, spare: &mut Func, s: &mut Scratch, stage: Stage)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if number_once(f, spare, s, stage, true) == Walked::ClaimFailed {
        number_once(f, spare, s, stage, false);
    }
}

/// Marks the blocks in which the next walk frees operations on `f32`. Returns whether it marked any.
fn mark_singles(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now }
    ensures { Stays s.old s.new × (s.new.stopped ≡ s.old.stopped) }
{
    s.singles.mark(f, &s.analyses, &mut s.walk.raised)
}

fn clear_singles(s: &mut Scratch, marked: usize)
    requires { marked ≤ BLOCKS }
    ensures { Stays s.old s.new }
{
    marks::clear(&mut s.walk.raised, marked);
}

/// As `number_values` in the early stage, and it frees operations on `f32` to run early.
pub fn number_and_free(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    let marked = f.nblocks;
    if !mark_singles(f, s) {
        return number_values(f, spare, s, Stage::Early);
    }
    // A line needs no mask where its operands are known to fit, those that a loop carries too.
    number_with_ranges(f, spare, s, Stage::Early, Phis::New);
    clear_singles(s, marked);
}

/// Returns whether it marked a counter for the next walk to widen.
fn mark_counters(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now }
    ensures { Stays s.old s.new × (s.new.stopped ≡ s.old.stopped) }
{
    let (reads, signed) = (&mut s.walk.counters, &mut s.ranges.signed);
    counters::mark(f, &s.analyses, &s.roles, reads, signed)
}

fn clear_counters(s: &mut Scratch, marked: usize)
    requires { marked ≤ REGS }
    ensures { Stays s.old s.new }
{
    counters::clear(&mut s.walk.counters, marked);
    counters::clear(&mut s.ranges.signed, marked);
}

/// Writes the counters of up to 32 bits on whole words.
pub fn widen_counters(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    let marked = f.nregs;
    if mark_counters(f, s) {
        number_with_ranges(f, spare, s, Stage::Early, Phis::New);
        clear_counters(s, marked);
    }
}

/// What needs each loop's test at its head, before rotation moves it. Folding comes last, since it
/// tidies the graph, which may then be out of SSA form.
pub fn settle_phis(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    widen_counters(f, spare, s);
    fold_constant_phis(f, spare, s);
}

fn number_once(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    stage: Stage,
    keeps_memory: bool,
) -> Walked
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    s.walk.threading.count = 0;
    s.walk.hints.forget_limits();
    still::claim(f, &mut s.analyses, keeps_memory);
    let walked = walk_values(f, spare, s, stage);
    sweep_dead(f, s, stage);
    walked
}

/// Numbers values under a claim for each value that comes round a loop, and again with no claim
/// if the walk gave up.
pub fn number_with_ranges(f: &mut Func, spare: &mut Func, s: &mut Scratch, stage: Stage, phis: Phis)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    let claims = claim_ranges(f, s, phis, stage == Stage::Early && phis != Phis::Walked);
    let first = number_once(f, spare, s, stage, true);
    let last = number_with_less(f, spare, s, stage, claims, first);
    ranges::claim_nothing(f, &mut s.analyses, &s.roles);
    if wants_another(last, claims) {
        number_values(f, spare, s, stage);
    }
}

/// A walk under claims that found no room may find it without them.
fn wants_another(walked: Walked, claims: bool) -> bool {
    match walked {
        Walked::Whole => false,
        Walked::ClaimFailed => true,
        Walked::NoRoom => claims,
    }
}

/// How many times a walk that gave up on a claim runs again without it.
const MAX_RETRIES: u32 = 2;

fn drop_claims(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now × ScratchSized s.old × Analyzed s.old.analyses f.now }
    ensures { ScratchSized s.new × Analyzed s.new.analyses f.now }
{
    ranges::claim_less(f, &mut s.analyses, &s.roles, &s.walk.phis)
}

fn number_with_less(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    stage: Stage,
    claims: bool,
    first: Walked,
) -> Walked
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    let mut walked = first;
    for counter in 0..MAX_RETRIES {
        if !claims || walked == Walked::Whole {
            return walked;
        }
        if !drop_claims(f, s) {
            return walked;
        }
        walked = number_once(f, spare, s, stage, true);
    }
    walked
}

/// Walks once more if a value that comes round a loop is always one number. A test on it may then
/// repeat the loop's own test, which the walk sees only before rotation moves that test to the
/// loop's end.
pub fn fold_constant_phis(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    if ranges::finds_constant_phi(f, &s.analyses, &s.roles, &mut s.ranges) {
        number_with_ranges(f, spare, s, Stage::Early, Phis::Walked);
        tidy_graph(f, spare, s);
    }
}

/// Returns whether anything was claimed.
fn claim_ranges(f: &Func, s: &mut Scratch, phis: Phis, is_close: bool) -> bool
    requires { Good f.now × ScratchSized s.old × Fresh f.now s.old }
    ensures { ScratchSized s.new × Fresh f.now s.new }
{
    if s.stopped || !s.analyses.has_loop() {
        return false;
    }
    s.ranges.is_close = is_close;
    if !ranges::search(f, &s.analyses, &s.roles, &mut s.ranges) {
        return false;
    }
    ranges::claim(f, &mut s.analyses, &s.roles, &s.ranges, &s.walk.phis, phis);
    true
}

/// A pass that has stopped leaves the function whole.
fn walk_values(f: &mut Func, spare: &mut Func, s: &mut Scratch, stage: Stage) -> Walked
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !is_ssa_so_far(f, s) {
        s.analyses.update(f);
        return Walked::Whole;
    }
    let walked = walk::walk(
        f,
        spare,
        &s.analyses,
        &mut s.roles,
        &mut s.walk,
        &mut s.lookup,
        stage,
    );
    keep_if_ssa(f, spare, s, walked);
    walked
}
