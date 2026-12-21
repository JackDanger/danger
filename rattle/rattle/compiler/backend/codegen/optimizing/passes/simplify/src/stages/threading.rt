// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rounds that thread jumps.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Ready as Ready_, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::branches::{costly, either, merges, spans};
use crate::diamonds::checked;
use crate::stages::carrying::{raise_flagged, raise_shared};
use crate::stages::lookups::after_walk;
use crate::steps::keep::Stopped;
use crate::steps::numbering::{build_ssa, number_and_free};
use crate::steps::still_loops::end_round;
use crate::steps::reshaping;
use crate::steps::round::flatten_left;
use crate::steps::tidying::{end_walks, tidy_round};
use crate::{Scratch, steps};
use equation_func::Tables as Equations;
use mid::Func;

const MAX_ROUNDS: u32 = 5;

/// Branches that can be flattened only late, one inside another, get more rounds, up to this many
/// in all.
const MAX_ROUNDS_FOR_NESTS: u32 = 11;

fn is_last_round(rounds: u32, due: u32) -> bool
    ensures { result ≡ false → rounds < 11 }
{
    rounds >= MAX_ROUNDS_FOR_NESTS || (rounds >= MAX_ROUNDS && rounds >= due)
}

fn rounds_due(f: &Func, rounds: u32, due: u32) -> u32 {
    if rounds >= MAX_ROUNDS && spans::has_idle_test(f) {
        return due.max(rounds.saturating_add(1));
    }
    due
}

/// In these first rounds threading looks at the next test alone, which leaves branches to flatten.
const PLAIN_ROUNDS: u32 = 2;

/// Threading can decide a switch whose number is known on an incoming edge, so masks wait for it.
pub fn thread_jumps(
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
    thread_rounds(f, spare, s, eq)?;
    // Where a load rose above a ladder of tests, the ladder may be flattened.
    let raised = raise_shared(f, spare, s);
    thread_again(f, spare, s, eq, raised)?;
    let tied = part_ties(f, spare, s);
    thread_again(f, spare, s, eq, tied)?;
    let parted = steps::part_sets(f, spare, s);
    thread_again(f, spare, s, eq, parted)?;
    flatten_left(f, spare, s, eq)
}

/// Tests for ties go first where the rounds left both orders as branches. Returns whether it may
/// have changed `f`.
fn part_ties(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new × (result ≡ false → Analyzed s.new.analyses f.new)
    }
{
    let Some(kind) = either::finds_ties(f, &s.analyses) else {
        return false;
    };
    either::part(f, spare, s, kind);
    true
}

fn thread_again(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
    changed: bool,
) -> Result<(), Stopped>
    requires {
        Ready_ f.old spare.old s.old
        × StateOk eq.old.state
        × (changed ≡ false → Analyzed s.old.analyses f.old)
    }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    if !changed {
        return Ok(());
    }
    thread_rounds(f, spare, s, eq)
}

/// Tidies and walks, if that may show an arm with a check, or join two tests.
fn show_checked(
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
    if !checked::hides_one(f, &s.analyses) && !merges::finds_span(f, &s.analyses.graph) {
        return Ok(());
    }
    thread_rounds(f, spare, s, eq)
}

/// A check that keeps an arm from being flattened goes before the branch.
fn check_one_arm(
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
    show_checked(f, spare, s, eq)?;
    raise_flagged(f, spare, s, eq)?;
    if !either::part_checks(f, spare, s) {
        return Ok(());
    }
    thread_rounds(f, spare, s, eq)
}

/// Each way into a join tests what it brings.
fn part_heads(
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
    if !costly::cut_heads(f, spare, s) {
        return Ok(());
    }
    reshaping::part_merges(f, spare, s, merges::Parting::Cut);
    thread_rounds(f, spare, s, eq)
}

/// Once for each arm of a branch.
pub fn check_first(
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
    part_heads(f, spare, s, eq)?;
    check_one_arm(f, spare, s, eq)?;
    check_one_arm(f, spare, s, eq)
}

fn thread_rounds(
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
    let mut rounds = 0;
    s.rounds_due = 0;
    loop {
        tidy_round(f, spare, s, rounds);
        steps::drop_idle_loops(f, spare, s);
        // A tidying would drop the new blocks.
        reshaping::open_round(f, spare, s, rounds);
        build_ssa(f, spare, s, eq)?;
        s.lookup.looks_on = rounds >= PLAIN_ROUNDS;
        number_and_free(f, spare, s);
        s.lookup.looks_on = false;
        after_walk(f, spare, s, eq, rounds)?;
        end_walks(f, s);
        rounds += 1;
        let due = rounds_due(f, rounds, s.rounds_due);
        if is_last_round(rounds, due) || !end_round(f, spare, s, rounds) {
            return Ok(());
        }
    }
}
