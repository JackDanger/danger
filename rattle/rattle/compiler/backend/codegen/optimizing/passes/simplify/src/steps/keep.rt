// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The checks by which a step's result is kept.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.simplify.specs.Fitting use Fitting };
ghost { from Rattle.simplify.specs.Kept use Built, Good, Ssa };
ghost { from Rattle.simplify.specs.Bounds.Lent use Ready as Ready_, Stays, Stepped };
ghost { from Rattle.simplify.specs.Moved use Noting };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify_theory.specs.Reshaped use Reshaped };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::branches::copies::has_room;
use crate::motion::{carried_check, hoist_check};
use crate::ssa::check;
use crate::steps::skipped::{Check, Room, Skip};
use crate::walk::state::Walked;
use crate::{Scratch, edit, motion, sink};
use equation_func::Tables as Equations;
use mid::Func;
use mid_func::shape;
use refusal::{Outcome, Refusal};

/// Whether steps may still run, and `f` is in SSA form.
pub fn is_ssa_so_far(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now }
    ensures {
        Stays s.old s.new
        × (T result → Ssa f.now s.new)
        × (T result → s.old.stopped ≡ false)
        × (s.new.walk ≡ s.old.walk)
    }
{
    hooks::mid(f);
    !s.stopped && is_ssa(f, s)
}

/// The stages end here: a step could not build SSA form, none may run any more, or the caller is to
/// make tables first.
#[derive(Clone, Copy)]
pub struct Stopped;

/// Lets no step run any more.
fn stop(s: &mut Scratch, skip: Skip)
    ensures { Stays s.old s.new × (s.new.walk ≡ s.old.walk) × (s.new.idle ≡ s.old.idle) }
{
    s.skipped.add(skip);
    s.stopped = true;
}

/// Stops at a failed check, and returns `passed`.
pub fn note_check(s: &mut Scratch, check: Check, passed: bool) -> bool
    ensures {
        (result ≡ passed)
        × Stays s.old s.new
        × (s.new.walk ≡ s.old.walk)
        × (s.new.idle ≡ s.old.idle)
    }
{
    if !passed {
        let why = Refusal::SearchRefused;
        s.outcome = Outcome::Refused {
            why,
            detail: check as u64,
        };
        stop(s, Skip::Refused { check });
    }
    passed
}

/// Stops where SSA form could not be written, and returns `fits`.
pub fn note_room(s: &mut Scratch, fits: bool, table: Room) -> bool
    ensures { (result ≡ fits) × Stays s.old s.new }
{
    if fits {
        return true;
    }
    if let Outcome::Ok = s.outcome {
        s.outcome = Outcome::Refused {
            why: Refusal::TooLarge,
            detail: 0,
        };
    }
    stop(s, Skip::NoRoom { table });
    false
}

/// Counts a step that is left out though later ones may run.
pub fn skip_for_room(s: &mut Scratch, table: Room)
    ensures { Stays s.old s.new }
{
    s.skipped.add(Skip::NoRoom { table });
}

/// Says so if a function of this size doesn't get the steps that copy loops.
pub fn note_size(f: &Func, s: &mut Scratch)
    ensures { Stays s.old s.new }
{
    if !has_room(f) {
        s.skipped.mention(Skip::TooLargeToGrow);
    }
}

pub fn is_ssa(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now }
    ensures { Stays s.old s.new × (T result → Ssa f.now s.old) × (s.new.walk ≡ s.old.walk) }
{
    let passed = check::holds(f, &s.analyses, &s.roles, &mut s.ssa_check);
    note_check(s, Check::Ssa, passed)
}

/// Whether `f` is in SSA form under `s.roles`. False refuses nothing: the caller builds the form
/// again.
pub fn is_still_ssa(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now }
    ensures { Stays s.old s.new }
{
    check::holds(f, &s.analyses, &s.roles, &mut s.ssa_check)
}

/// Whether a step found room for what it built, and built a well-formed function.
pub fn is_whole(spare: &Func, s: &mut Scratch) -> bool
    ensures { Stays s.old s.new × (T result → Good spare.now) }
{
    if s.stopped {
        return false;
    }
    if spare.full {
        skip_for_room(s, Room::Function);
        return false;
    }
    note_check(s, Check::WellFormed, shape::fits(spare))
}

/// Replaces `f` by `spare` if that is in SSA form over the same dominator tree.
pub fn keep_if_ssa(f: &mut Func, spare: &Func, s: &mut Scratch, walked: Walked)
    requires {
        Ready_ f.old spare.now s.old × Built f.old spare.now s.old × Analyzed s.old.analyses f.old
    }
    ensures { Stepped f.old f.new spare.now s.new × Analyzed s.new.analyses f.new }
{
    if walked == Walked::ClaimFailed {
        return;
    }
    if is_whole(spare, s) && is_ssa(spare, s) {
        s.analyses.replace(f, spare);
    }
}

/// What a step that renames registers has written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Renamed {
    Nothing,
    /// It had something to do, and no room to find what is live.
    NoRoom,
    All,
}

/// Replaces `f` by `spare` if the equations that were proposed hold.
pub fn keep_if_renamed(
    f: &mut Func,
    spare: &Func,
    s: &mut Scratch,
    eq: &mut Equations,
    renamed: Renamed,
)
    requires { Ready_ f.old spare.now s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.now s.new × StateOk eq.new.state × Analyzed s.new.analyses f.new
    }
{
    if !can_check(s, eq, renamed) {
        return;
    }
    if !is_whole(spare, s) {
        return;
    }
    if note_check(s, Check::Rename, check_rename::holds(f, spare, eq)) {
        s.analyses.replace(f, spare);
    }
}

fn can_check(s: &mut Scratch, eq: &Equations, renamed: Renamed) -> bool
    ensures { Stays s.old s.new }
{
    match renamed {
        Renamed::Nothing => false,
        Renamed::NoRoom => {
            skip_for_room(s, Room::Liveness);
            false
        }
        Renamed::All if eq.entries.is_full() => {
            skip_for_room(s, Room::Equations);
            false
        }
        Renamed::All => true,
    }
}

/// Replaces `f` by `spare` if the check of the reshaping holds, and leaves the analyses as they
/// are.
pub fn keep_if_reshaped(f: &mut Func, spare: &Func, s: &mut Scratch)
    requires { Ready_ f.old spare.now s.old }
    ensures value { Stepped f.old f.new spare.now s.new }
    ensures analyses { s.new.analyses ≡ s.old.analyses }
{
    if is_whole(spare, s) {
        keep_if_same(f, spare, s);
    }
}

/// As `keep_if_reshaped`, where the rows of `spare` are those of `f`, at the places in
/// `s.tidy.moved`.
pub fn keep_if_copied(f: &mut Func, spare: &Func, s: &mut Scratch)
    requires {
        Ready_ f.old spare.now s.old
        × Fitting f.old spare.now
        × Noting f.old spare.now s.old.tidy.moved
    }
    ensures { Stepped f.old f.new spare.now s.new }
{
    if spare.full {
        return;
    }
    let fits = shape::fits_around_rows(spare);
    let same = fits && check_reshape::holds_where_moved(f, spare, &s.origins, &s.tidy.moved);
    if note_check(s, Check::WellFormed, fits) {
        replace_if_same(f, spare, s, same);
    }
}

fn keep_if_same(f: &mut Func, spare: &Func, s: &mut Scratch)
    requires { Ready_ f.old spare.now s.old × Good spare.now }
    ensures { Stepped f.old f.new spare.now s.new × (s.new.analyses ≡ s.old.analyses) }
{
    let passed = check_reshape::holds(f, spare, &s.origins);
    replace_if_same(f, spare, s, passed);
}

fn replace_if_same(f: &mut Func, spare: &Func, s: &mut Scratch, passed: bool)
    requires {
        Ready_ f.old spare.now s.old
        × Good spare.now
        × (passed ≡ true → Reshaped (graph f.old) (graph spare.now))
    }
    ensures { Stepped f.old f.new spare.now s.new × (s.new.analyses ≡ s.old.analyses) }
{
    if note_check(s, Check::Reshape, passed) {
        edit::replace_with(f, spare);
    }
}

/// Replaces `f` by `spare` if the check of the moved loads holds.
pub fn keep_if_carried(f: &mut Func, spare: &Func, s: &mut Scratch)
    requires { Ready_ f.old spare.now s.old }
    ensures { Stepped f.old f.new spare.now s.new }
{
    if !is_whole(spare, s) {
        return;
    }
    let passed = carried_check::holds(f, spare, &s.plans);
    if note_check(s, Check::Carried, passed) {
        edit::replace_with(f, spare);
    }
}

/// Replaces `f` by `spare` if the check of the second versions holds.
pub fn keep_if_versioned(f: &mut Func, spare: &Func, s: &mut Scratch)
    requires { Ready_ f.old spare.now s.old }
    ensures { Stepped f.old f.new spare.now s.new }
{
    if !is_whole(spare, s) {
        return;
    }
    let passed = motion::versions::check::holds(f, spare, &s.versions);
    if note_check(s, Check::Versions, passed) {
        edit::replace_with(f, spare);
    }
}

/// Replaces `f` by `spare` if the check of the lines that moved down holds.
pub fn keep_if_sunk(f: &mut Func, spare: &Func, s: &mut Scratch)
    requires { Ready_ f.old spare.now s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.now s.new × Analyzed s.new.analyses f.new }
{
    if !is_whole(spare, s) {
        return;
    }
    let passed = sink::check::holds(f, spare, &s.sink.plan, &mut s.sink_check);
    if note_check(s, Check::Sunk, passed) {
        s.analyses.replace(f, spare);
    }
}

/// Replaces `f` by `spare` if the check of the lines that changed places holds.
pub fn keep_if_packed(f: &mut Func, spare: &Func, s: &mut Scratch)
    requires { Ready_ f.old spare.now s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.now s.new × Analyzed s.new.analyses f.new }
{
    if !is_whole(spare, s) {
        return;
    }
    let passed = sink::packs::check::holds(f, spare, &s.packs.from, &mut s.packs.taken);
    if note_check(s, Check::Packed, passed) {
        s.analyses.replace(f, spare);
    }
}

/// Replaces `f` by `spare` if the check of the lines on shared words holds. Returns whether it did.
pub fn keep_if_merged(f: &mut Func, spare: &Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.now s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.now s.new × Analyzed s.new.analyses f.new }
{
    if !is_whole(spare, s) {
        return false;
    }
    let passed = sink::merged::check::holds(f, spare, &s.merged.plan, &mut s.merged.seen);
    if !note_check(s, Check::Merged, passed) {
        return false;
    }
    s.analyses.replace(f, spare);
    true
}

/// Replaces `f` by `spare` if the check of the hoisting holds and `spare` is in SSA form.
pub fn keep_if_hoisted(f: &mut Func, spare: &Func, s: &mut Scratch)
    requires { Ready_ f.old spare.now s.old × Ssa f.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.now s.new × Analyzed s.new.analyses f.new }
{
    if !is_whole(spare, s) {
        return;
    }
    let passed = hoist_check::holds(f, spare, &s.analyses, &s.roles, &mut s.hoist_check);
    if note_check(s, Check::Hoist, passed) && is_ssa(spare, s) {
        s.analyses.replace(f, spare);
    }
}
