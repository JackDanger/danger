// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One round of threading jumps and flattening diamonds.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.specs.Nest use Nest };
ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };
ghost {
  from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, ScratchSized, Stays, Stepped
};
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::analyses::Analyses;
use crate::branches::{chains, copies, picks};
use crate::diamonds::{Threaded, Wanted, folds, forks, nests, shared};
use crate::ssa::roles::Roles;
use crate::steps::keep::{Stopped, is_ssa, keep_if_carried, keep_if_reshaped};
use crate::steps::rebuilding::{tidy_and_walk, walk_with_preheaders};
use crate::steps::start_copy;
use crate::walk::threading::Copies;
use crate::{Scratch, diamonds};
use equation_func::Tables as Equations;
use mid::Func;

/// A large function has edges to thread in every round. After this many rounds, a branch that no
/// copy comes near waits no longer.
const PATIENCE_LIMIT: u32 = 3;

/// In these first rounds no edge that gives a clamp's bound is threaded, which leaves time to
/// flatten both of its tests.
const MAX_SPARING_ROUNDS: u32 = 2;

/// Returns whether it changed `f`. The check of SSA form waits for a diamond that is to go.
fn flatten_found(f: &mut Func, s: &mut Scratch, wanted: Wanted) -> bool
    requires { Good f.old × Analyzed s.old.analyses f.old }
    ensures { Kept_ f.old f.new × (result ≡ false → f.new ≡ f.old) × Stays s.old s.new }
{
    s.recurrences.fill(f, &s.analyses, &s.roles);
    s.threaded.fill(f, &s.walk.threading);
    if !diamonds::finds(
        f,
        &s.analyses,
        &s.roles,
        &s.recurrences,
        wanted,
        &s.threaded,
    ) || !is_ssa(f, s)
    {
        return false;
    }
    diamonds::flatten_all(
        f,
        &s.analyses.graph,
        &s.analyses.loops,
        &s.roles,
        &s.recurrences,
        wanted,
        &s.threaded,
    )
}

/// Returns whether another round may find more. `rounds` is how many rounds have gone.
pub fn thread_or_flatten(f: &mut Func, spare: &mut Func, s: &mut Scratch, rounds: u32) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    if s.stopped {
        return false;
    }
    let proposed = spare_bounds(f, s, rounds);
    // The last value numbering proposed the edges to thread.
    let wanted = if s.walk.threading.count == 0 || rounds >= PATIENCE_LIMIT {
        Wanted::Unthreaded
    } else {
        Wanted::BeforeThreading
    };
    let changed = flatten_found(f, s, wanted);
    let forked = prepare_round(f, spare, s, rounds, wanted, changed);
    if s.walk.threading.count == 0 {
        let found = changed || forked || diamonds::hides_one(f, &s.analyses.graph, &s.roles);
        if found || proposed == 0 {
            return found;
        }
    }
    take_up_spared(s, proposed);
    start_copy(f, spare, s);
    copies::copy_all(f, spare, &mut s.origins, &s.walk.threading);
    keep_if_reshaped(f, spare, s);
    true
}

/// Returns whether it changed `f`, which is then no longer in SSA form.
fn flatten_short(f: &mut Func, spare: &Func, s: &mut Scratch, wanted: Wanted) -> bool
    requires { Ready_ f.old spare.now s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.now s.new × (result ≡ false → Analyzed s.new.analyses f.new)
    }
{
    if !s.analyses.has_loop() || s.stopped {
        return false;
    }
    flatten_found(f, s, wanted)
}

/// In a function with a loop, flattens the short counts that the rounds left.
pub fn flatten_left(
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
    if !flatten_short(f, spare, s, Wanted::Left) {
        return Ok(());
    }
    tidy_and_walk(f, spare, s, eq)
}

/// Copies the arms that the two branches of a `max` share, where they wait for nothing that a loop
/// carries. Returns whether it wrote any.
fn part_folds(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    if s.stopped {
        return false;
    }
    s.recurrences.fill(f, &s.analyses, &s.roles);
    let copies = &mut s.walk.threading;
    folds::part(
        f,
        &s.analyses,
        &s.roles,
        &s.recurrences,
        copies,
        &mut s.threaded,
    );
    if s.walk.threading.count == 0 {
        return false;
    }
    start_copy(f, spare, s);
    copies::copy_all(f, spare, &mut s.origins, &s.walk.threading);
    keep_if_reshaped(f, spare, s);
    true
}

/// Joins what `part_folds` copied.
fn join_folds(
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
    if part_folds(f, spare, s) {
        walk_with_preheaders(f, spare, s, eq)
    } else {
        Ok(())
    }
}

/// A `max` has one branch inside another.
const MAX_UNROLLED_ROUNDS: u32 = 2;

/// Flattens the choices that waited for a loop which is now unrolled whole, but not beside
/// operations on lanes, where a float may be a word of a vector.
pub fn flatten_unrolled(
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
    if s.unroll.grown == 0 || diamonds::has_lanes(f) {
        return Ok(());
    }
    join_folds(f, spare, s, eq)?;
    for counter in 0..MAX_UNROLLED_ROUNDS {
        if !flatten_short(f, spare, s, Wanted::Unrolled) {
            return Ok(());
        }
        walk_with_preheaders(f, spare, s, eq)?;
    }
    Ok(())
}

/// Spares what a table or a clamp needs of the copies that threading proposed. Returns how many
/// there were before the clamps'.
fn spare_bounds(f: &Func, s: &mut Scratch, rounds: u32) -> usize
    requires { Good f.now × Analyzed s.old.analyses f.now }
    ensures { Stays s.old s.new }
{
    picks::keep(f, &s.analyses, &mut s.walk.threading, &mut s.threaded);
    diamonds::spare_idle(f, &s.analyses, &mut s.walk.threading);
    chains::spare(f, &s.analyses, &mut s.walk.threading);
    let proposed = s.walk.threading.count;
    if rounds <= MAX_SPARING_ROUNDS {
        diamonds::spare(f, &s.analyses, &mut s.walk.threading);
        let (g, roles) = (&s.analyses.graph, &s.roles);
        diamonds::spare_picks(f, g, roles, &mut s.walk.threading);
    }
    proposed
}

/// Where every edge was spared and that let nothing be flattened, they are threaded after all.
fn take_up_spared(s: &mut Scratch, proposed: usize)
    ensures { Stays s.old s.new }
{
    if s.walk.threading.count == 0 {
        s.walk.threading.count = proposed;
    }
}

/// The rounds that are due once two loops are joined or arms are parted.
const ROUNDS_AFTER_JOIN: u32 = 3;

/// A flattened branch may be the arm of another, which the next round can flatten.
const ROUNDS_AFTER_FLATTENING: u32 = 2;

/// Leaves what the next round can flatten. Returns whether it planned to move a load.
fn prepare_round(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    rounds: u32,
    wanted: Wanted,
    has_flattened: bool,
) -> bool
    requires {
        Ready_ f.old spare.old s.old
        × Linked s.old.analyses.graph
        × Nest s.old.analyses.loops s.old.analyses.graph
    }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    let copies = s.walk.threading.count;
    let (listed, ends) = (&mut s.walk.threading, &mut s.threaded);
    propose_copies(f, &s.analyses, &s.roles, listed, ends, wanted);
    let more = if s.walk.threading.count > copies {
        ROUNDS_AFTER_JOIN
    } else if has_flattened {
        ROUNDS_AFTER_FLATTENING
    } else {
        0
    };
    s.rounds_due = s.rounds_due.max(rounds.saturating_add(more));
    rounds <= PATIENCE_LIMIT && wanted == Wanted::Unthreaded && raise_loads(f, spare, s)
}

/// Proposes the copies after which a branch can be flattened. Shared arms wait for threading, which
/// makes most of them.
fn propose_copies(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    copies: &mut Copies,
    ends: &mut Threaded,
    wanted: Wanted,
)
    requires { Good f.now × Linked a.now.graph × Nest a.now.loops a.now.graph }
    ensures { OnlyListed copies.old copies.new }
{
    nests::join(f, a, roles, copies, ends);
    if wanted == Wanted::Unthreaded {
        shared::part(f, a, roles, copies, ends);
    }
}

/// Moves a load that both arms of a branch make above the branch. Returns whether it planned any.
fn raise_loads(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Linked s.old.analyses.graph }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    if !plan_forks(f, s) {
        return false;
    }
    end_unreached(f, spare, s);
    // The copy dropped each `Nop`, so a load may stand in another row.
    if plan_forks(f, s) {
        start_copy(f, spare, s);
        forks::move_loads(f, spare, &mut s.plans);
        keep_if_carried(f, spare, s);
    }
    true
}

fn plan_forks(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now × ScratchSized s.old × Linked s.old.analyses.graph }
    ensures { Stays s.old s.new }
{
    s.plans.clear(f.nblocks);
    s.threaded.fill(f, &s.walk.threading);
    let g = &s.analyses.graph;
    forks::plan(f, g, &s.roles, &s.threaded, &mut s.plans)
}

/// A block that no run reaches may still name an arm, which only its branch may enter. The copy
/// also drops each `Nop`, so that the check finds the rows side by side.
pub fn end_unreached(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Linked s.old.analyses.graph }
    ensures { Stepped f.old f.new spare.new s.new × (s.new.analyses ≡ s.old.analyses) }
{
    start_copy(f, spare, s);
    copies::end_unreached(spare, &mut s.origins, &s.analyses.graph);
    keep_if_reshaped(f, spare, s);
}
