// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps that copy, part or add blocks round loops and joins.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, ScratchSized, Stays, Stepped
};
ghost { from Rattle.simplify.specs.TheConstants use unroll-limits-ROOMS as ROOMS };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.vector.specs.Chains use ChainReady };

use crate::branches::{copies, merges};
use crate::ssa::roles::Role;
use crate::steps::keep::{is_whole, keep_if_hoisted, keep_if_reshaped, is_ssa_so_far};
use crate::steps::tidying::{merge_stores, tidy_graph};
use crate::steps::{exits, start_copy};
use crate::unroll::limits::{Plans, ROOMS};
use crate::unroll::measure::note_writers;
use crate::unroll::peel::peel;
use crate::unroll::unswitch::{MAX_TESTS, Round, Writers, finds as finds_kept_test, unswitch};
use crate::unroll::{firsts, latches, limits, states};
use crate::walk::memory::blocked::{Sight, mark_copies};
use crate::{Scratch, edit};
use mid::{Func, REGS};
use vector::chain::Chain;

/// Returns whether it wrote a peeled copy, which its check may refuse. The last walk was of `f`.
pub fn peel_loops(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new × (result ≡ false → Analyzed s.new.analyses f.new)
    }
{
    if !s.analyses.has_loop() || s.stopped {
        return false;
    }
    start_copy(f, spare, s);
    if !peel(
        f,
        spare,
        &mut s.origins,
        &s.analyses,
        &s.roles,
        &s.walk,
        &mut s.twins,
    ) {
        return false;
    }
    keep_if_reshaped(f, spare, s);
    true
}

/// Whether more loops may be peeled once their counters are seen to rise.
pub fn hides_counters(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now × Analyzed s.old.analyses f.now }
    ensures { Stays s.old s.new }
{
    firsts::finds_hidden(f, &s.analyses, &s.roles, &s.walk, &mut s.twins)
}

/// Returns whether it wrote a loop for each state, which its check may refuse.
pub fn split_states(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    if s.stopped {
        return false;
    }
    note_writers(f, &mut s.unroll);
    let writers = states::StateWriters {
        roles: &s.roles,
        rows: &s.unroll,
    };
    if !states::finds(f, &s.analyses, &writers, &mut s.twins, &mut s.marks) {
        return false;
    }
    start_copy(f, spare, s);
    let writers = states::StateWriters {
        roles: &s.roles,
        rows: &s.unroll,
    };
    if !states::split_loops(
        f,
        spare,
        &mut s.origins,
        &s.analyses,
        &writers,
        &mut s.twins,
        &mut s.last_turn,
        &mut s.marks,
    ) {
        return false;
    }
    keep_if_reshaped(f, spare, s);
    true
}

/// Writes to `spare` the function with its latches parted. Returns whether any were.
fn write_parted(f: &Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.now spare.old s.old × Analyzed s.old.analyses f.now }
    ensures { Sized spare.new × ScratchSized s.new × (s.new.analyses ≡ s.old.analyses) }
{
    note_writers(f, &mut s.unroll);
    if !latches::finds(f, &s.analyses, &s.roles, &s.unroll) {
        return false;
    }
    start_copy(f, spare, s);
    let writers = states::StateWriters {
        roles: &s.roles,
        rows: &s.unroll,
    };
    latches::part(
        f,
        spare,
        &mut s.origins,
        &s.analyses,
        &writers,
        &mut s.marks,
    )
}

/// Returns whether it may have changed `f`, which is then no longer in SSA form. The tidying comes
/// first, since it would drop the new heads, and only where a trial finds a loop to part.
pub fn part_latches(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → Analyzed s.new.analyses f.new)
        × Fresh f.new s.new
    }
{
    if s.stopped || !write_parted(f, spare, s) {
        return false;
    }
    tidy_graph(f, spare, s);
    if s.stopped {
        return true;
    }
    if write_parted(f, spare, s) {
        keep_if_reshaped(f, spare, s);
        s.analyses.update(f);
    }
    true
}

/// Takes one more test out of each loop. Returns whether it wrote a copy, which its check may refuse.
fn unswitch_once(f: &mut Func, spare: &mut Func, s: &mut Scratch, round: Round) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    start_copy(f, spare, s);
    let writers = Writers {
        roles: &s.roles,
        hoisted: &s.hoist,
    };
    if !unswitch(
        f,
        spare,
        &mut s.origins,
        &s.analyses,
        &writers,
        round,
        &mut s.twins,
    ) {
        return false;
    }
    keep_if_reshaped(f, spare, s);
    s.analyses.update(f);
    true
}

/// Returns whether it wrote a second loop, which its check may refuse. The last hoisting was of
/// `f`.
pub fn unswitch_loops(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return false;
    }
    if !finds_kept_test(f, &s.analyses, &s.roles, &s.hoist) {
        return false;
    }
    let hoisted = f.nblocks;
    for nth in 0..MAX_TESTS {
        if !unswitch_once(f, spare, s, Round { nth, hoisted }) {
            return nth > 0;
        }
    }
    true
}

fn add_rooms(f: &mut Func, spare: &mut Func, s: &mut Scratch, plans: &Plans)
    requires {
        Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old × (f.old.nregs + ROOMS ≤ REGS)
    }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    for k in 0..ROOMS {
        s.roles.of[f.nregs + k] = Role::Value;
    }
    if is_ssa_so_far(f, s) {
        limits::write::add_rooms(f, spare, &s.roles, plans);
        keep_if_hoisted(f, spare, s);
    }
}

fn add_steps(f: &mut Func, spare: &mut Func, s: &mut Scratch, plans: &Plans)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    start_copy(f, spare, s);
    limits::write::add_steps(f, spare, &mut s.origins, &s.analyses, plans);
    keep_if_reshaped(f, spare, s);
    s.analyses.update(f);
}

fn copy_limited(f: &mut Func, spare: &mut Func, s: &mut Scratch, plans: &Plans)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    start_copy(f, spare, s);
    limits::write::copy_loops(f, spare, &mut s.origins, &s.analyses, plans, &mut s.twins);
    keep_if_reshaped(f, spare, s);
    s.analyses.update(f);
}

/// Returns whether it wrote a second loop, which its check may refuse. The last hoisting was of
/// `f`.
pub fn write_limits(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped || f.nregs + ROOMS > REGS {
        return false;
    }
    note_writers(f, &mut s.unroll);
    let sight = limits::Sight {
        writers: Writers {
            roles: &s.roles,
            hoisted: &s.hoist,
        },
        rows: &s.unroll,
    };
    let Some(plans) = limits::search(f, &s.analyses, &sight) else {
        return false;
    };
    add_rooms(f, spare, s, &plans);
    add_steps(f, spare, s, &plans);
    copy_limited(f, spare, s, &plans);
    true
}

pub fn rotate_loops(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if !s.stopped {
        start_copy(f, spare, s);
        copies::rotate(f, spare, &mut s.origins, &s.analyses, &s.maps);
        keep_if_reshaped(f, spare, s);
    }
}

pub fn rotate_tests(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if !s.stopped {
        start_copy(f, spare, s);
        copies::rotate_tests(f, spare, &mut s.origins, &s.analyses);
        keep_if_reshaped(f, spare, s);
    }
}

pub fn insert_preheaders(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    if !s.stopped {
        start_copy(f, spare, s);
        copies::insert_preheaders(spare, &mut s.origins, &s.analyses);
        keep_if_reshaped(f, spare, s);
        s.analyses.update(f);
    }
}

/// Returns whether it may have changed `f`, which is then no longer in SSA form.
pub fn insert_merges(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × Fresh f.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    if s.stopped {
        return false;
    }
    if !merges::finds_chain(f, &s.analyses) {
        return false;
    }
    start_copy(f, spare, s);
    if !merges::insert(f, spare, &mut s.origins, &s.analyses) {
        return false;
    }
    keep_if_reshaped(f, spare, s);
    s.analyses.update(f);
    true
}

/// Gathers exits. From here up to `end_walks` a walk proposes copies, for the round to take up.
pub fn open_round(f: &mut Func, spare: &mut Func, s: &mut Scratch, rounds: u32)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    s.walk.threading.is_wanted = true;
    exits::gather_by_round(f, spare, s, rounds);
}

pub fn part_merges(f: &mut Func, spare: &mut Func, s: &mut Scratch, kind: merges::Parting)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    if s.stopped {
        return;
    }
    if !merges::finds_join(f, &s.analyses, kind) {
        return;
    }
    start_copy(f, spare, s);
    if !merges::part(f, spare, &mut s.origins, &s.analyses, kind) {
        return;
    }
    keep_if_reshaped(f, spare, s);
    s.analyses.update(f);
}

/// Returns whether it may have changed `f`.
pub fn insert_fronts(f: &mut Func, spare: &mut Func, s: &mut Scratch, chain: &mut Chain) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old × ChainReady chain.old }
    ensures {
        Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new × ChainReady chain.new
    }
{
    if !copies::wants_front(f, &s.analyses, chain) {
        return false;
    }
    start_copy(f, spare, s);
    if !copies::insert_fronts(f, spare, &mut s.origins, &s.analyses, chain) {
        return false;
    }
    keep_if_reshaped(f, spare, s);
    s.analyses.update(f);
    true
}

/// Writes a load and a store for each word of a copy that would wait for the stores before it, so
/// that the next walk hands the words on. Stores merge first, so that it loads whole what one store
/// will write. The last walk wrote `f`. Returns whether it parted them; stores may merge either
/// way.
pub fn part_copies(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    let sight = Sight {
        f,
        analyses: &s.analyses,
        roles: &s.roles,
        values: &s.walk.values,
        walked: &s.walk.edges.walked,
        known: (s.walk.places.walked.regs, s.walk.places.walked.blocks),
    };
    if !mark_copies(&sight, &mut s.parted) || s.stopped {
        return false;
    }
    merge_stores(f, s);
    if !expand::parted::part(f, spare, &s.parted) || !is_whole(spare, s) {
        s.analyses.update(f);
        return false;
    }
    for r in f.nregs..spare.nregs {
        s.roles.of[r] = Role::Value;
    }
    edit::replace_with(f, spare);
    s.analyses.update(f);
    true
}

pub fn part_returns(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    if copies::has_return_after_call(f) && !s.stopped {
        start_copy(f, spare, s);
        copies::part_returns(f, spare, &mut s.origins);
        keep_if_reshaped(f, spare, s);
        tidy_graph(f, spare, s);
    }
}

pub fn insert_exits(f: &mut Func, spare: &mut Func, s: &mut Scratch, is_wanted: bool)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if is_wanted && !s.stopped && s.analyses.has_loop() {
        start_copy(f, spare, s);
        copies::insert_exits(f, spare, &mut s.origins, &s.analyses);
        keep_if_reshaped(f, spare, s);
    }
}
