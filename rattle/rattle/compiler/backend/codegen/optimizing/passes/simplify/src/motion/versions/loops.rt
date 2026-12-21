// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Goes over the loops of a function, and gives each the version that suits it.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost {
  from Rattle.simplify.specs.TheConstants use
    motion-versions-plan-AT_ONCE as AT_ONCE, motion-versions-plan-FACTS as FACTS
};
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.Checks.Versions use Chosen as Chosen_, Listed };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use crate::branches::copies::{has_room, may_grow};
use crate::motion::versions::last::Choice;
use crate::motion::versions::plan::{AT_ONCE, Claim, FACTS, Place, Plan};
use crate::motion::versions::search::Version;
use crate::motion::versions::search::blocks::Blocks;
use crate::motion::versions::write::{ALL, write_one};
use crate::motion::versions::{last, sums};
use crate::unroll::peel::Loop;
use ids::{Label, Run};
use mid::Func;

/// What the versions are for.
#[derive(Clone, Copy, PartialEq)]
pub enum Wanted {
    Bases,
    Words,
    Lanes,
}

/// The test of a loop whose last turn gets a copy.
fn last_turn(turns: &Loop, blocks: &mut Blocks, wanted: Wanted) -> Option<Choice>
    requires { Turns turns.now }
    ensures { IfSome result λ t. Listed turns.now.f.now blocks.new × (0 < blocks.new.len) }
{
    if !blocks.list(turns) || blocks.len == 0 {
        return None;
    }
    match wanted {
        Wanted::Bases => None,
        Wanted::Words => last::find(turns.f, blocks),
        Wanted::Lanes => match last::find_kept(turns.f, blocks) {
            None => last::find_ring(turns.f, blocks),
            found => found,
        },
    }
}

fn is_chosen(v: &mut Version, turns: &Loop, wanted: Wanted) -> bool
    requires { Turns turns.now }
    ensures { T result → Chosen_ turns.now.f.now v.new }
{
    match wanted {
        Wanted::Bases if v.find_bases(turns) => true,
        Wanted::Bases => v.find_past_calls(turns),
        Wanted::Words => v.find(turns),
        Wanted::Lanes => false,
    }
}

/// Whether some loop is to have a second version.
#[inline(never)]
pub fn finds<'a>(f: &'a Func, analyses: &'a Analyses, wanted: Wanted) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    if !may_grow(f) {
        return false;
    }
    let mut v = Version::new();
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        if !analyses.loops.is_head[head.id as usize] {
            continue;
        }
        let turns = Loop { f, analyses, head };
        if is_chosen(&mut v, &turns, wanted) {
            return true;
        }
        if last_turn(&turns, &mut v.blocks, wanted).is_some() {
            return true;
        }
        if sums::find(&turns, &mut v.blocks, wanted).is_some() {
            return true;
        }
    }
    false
}

/// Returns how many facts the loop's version took.
fn write_loop(
    turns: &Loop,
    out: &mut Func,
    plan: &mut Plan,
    v: &mut Version,
    wanted: Wanted,
    first: usize,
) -> usize
    requires {
        Turns turns.now
        × Sized out.old
        × EndsIn out.old
        × (turns.now.f.now.nblocks ≤ out.old.nblocks)
        × (first + AT_ONCE ≤ FACTS)
    }
    ensures { Grew out.old out.new × (result ≤ AT_ONCE) }
{
    if is_chosen(v, turns, wanted) {
        write_one(turns.f, out, plan, v, first);
        return ALL;
    }
    if let Some(choice) = last_turn(turns, &mut v.blocks, wanted) {
        last::write(turns.f, out, plan, &v.blocks, choice);
        return 0;
    }
    match sums::find(turns, &mut v.blocks, wanted) {
        Some(count) => sums::write(turns.f, out, plan, &v.blocks, count, first),
        None => 0,
    }
}

/// Adds the versions to `out`, a copy of `f`.
#[inline(never)]
pub fn write<'a>(
    f: &'a Func,
    out: &mut Func,
    analyses: &'a Analyses,
    plan: &mut Plan,
    wanted: Wanted,
)
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
    }
    ensures { Sized out.new }
{
    for b in 0..f.nblocks {
        plan.claims[b] = Claim {
            place: Place::Start {
                block: Label { id: b as u32 },
            },
            set: Run { first: 0, len: 0 },
            mask: 0,
            measures: None,
        };
    }
    let mut v = Version::new();
    let mut first = 0;
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        if first + AT_ONCE > FACTS || !has_room(out) {
            return;
        }
        if !analyses.loops.is_head[head.id as usize] {
            continue;
        }
        let turns = Loop { f, analyses, head };
        first += write_loop(&turns, out, plan, &mut v, wanted, first);
    }
}
