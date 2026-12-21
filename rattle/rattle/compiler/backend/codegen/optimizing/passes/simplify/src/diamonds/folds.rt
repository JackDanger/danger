// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for the branches of a fold by `max` or `min` whose loop is unrolled whole. Its first
//! items often change the answer, so the branches miss. Two of them share an arm, and with arms of
//! their own they can be flattened.

ghost { from Rattle.mid.specs.Shape use Within as RunWithin };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::analyses::Analyses;
use crate::blocks::rows_of;
use crate::diamonds::recurrences::Recurrences;
use crate::diamonds::shared::{goes_to, propose};
use crate::diamonds::{Threaded, diamond_at, input_of};
use crate::ssa::roles::Roles;
use crate::walk::threading::Copies;
use ids::{Class, Label, Run};
use mid::{BLOCKS, Func, Inst, REGS, Term, Test};
use mid_flow::graph::Graph;
use mid_flow::loops::{Loops, Within};
use mid_func::operand::same;

/// Whether the arms hand on different floats.
fn hand_floats(f: &Func, yes: Run, no: Run) -> bool
    requires { Good f.now × RunWithin yes f.now.ninsts × RunWithin no f.now.ninsts }
{
    for row in yes.first..yes.first + yes.len {
        if let Inst::Move { dst, src } = f.insts[row as usize] {
            if f.classes[dst.id as usize % REGS] == Class::Float
                && !same(src, input_of(f, no, dst))
            {
                return true;
            }
        }
    }
    false
}

fn ways_in(g: &Graph, b: Label) -> u32 {
    if (b.id as usize) < BLOCKS {
        g.npreds(b)
    } else {
        0
    }
}

/// How many jumps may lie between a turn of the fold and the test that may end it.
const MAX_JUMPS: u32 = 4;

/// The block at which the straight way from `from` ends.
fn straight_on(f: &Func, g: &Graph, from: Label) -> Label {
    let mut at = from;
    for counter in 0..MAX_JUMPS {
        if let Term::Jump { to } = f.blocks[at.id as usize % BLOCKS].term {
            if ways_in(g, to) == 1 {
                at = to;
            }
        }
    }
    at
}

fn is_below_head(loops: &Loops, head: Label, b: Label) -> bool {
    b.id != head.id && (b.id as usize) < BLOCKS && loops.is_in(head, b)
}

fn is_diamond(f: &Func, g: &Graph, b: Label) -> bool
    requires { Good f.now }
{
    (b.id as usize) < f.nblocks && diamond_at(f, g, b).is_some()
}

/// Whether the fold may end after this turn, or the turns that ended it early join here. Such a
/// fold keeps this branch: as selects its turns would wait for each other, with a test between
/// them. A choice that follows at once is no such test.
pub fn may_end(f: &Func, g: &Graph, loops: &Loops, merge: Label) -> bool
    requires { Good f.now }
{
    if merge.id as usize >= BLOCKS {
        return false;
    }
    let Within::Loop { head } = loops.innermost(merge) else {
        return false;
    };
    let last = straight_on(f, g, merge);
    if is_diamond(f, g, last) {
        return false;
    }
    let end = f.blocks[last.id as usize % BLOCKS].term;
    match end {
        Term::Jump { to } => ways_in(g, to) > 2 && !loops.is_head[to.id as usize % BLOCKS],
        Term::Branch {
            test: Test::Int { .. },
            yes,
            no,
        } => is_below_head(loops, head, yes) && is_below_head(loops, head, no),
        _ => false,
    }
}

fn part_at(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    b: Label,
    copies: &mut Copies,
    ends: &mut Threaded,
)
    requires { Good f.now × (b.id < BLOCKS) }
    ensures { OnlyListed copies.old copies.new }
{
    let block = f.blocks[b.id as usize];
    let Term::Branch {
        test: Test::Float { .. },
        yes,
        no,
    } = block.term
    else {
        return;
    };
    let (Some(one), Some(other)) = (goes_to(f, a, roles, yes), goes_to(f, a, roles, no)) else {
        return;
    };
    if a.loops.depth[b.id as usize] > 0
        && one.id == other.id
        && yes.id != no.id
        && hand_floats(f, rows_of(f, yes), rows_of(f, no))
        && !may_end(f, &a.graph, &a.loops, one)
    {
        propose(a, copies, ends, b, yes);
        propose(a, copies, ends, b, no);
    }
}

/// Lists the copies, in the place of any others.
pub fn part(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    waits: &Recurrences,
    copies: &mut Copies,
    ends: &mut Threaded,
)
    requires { Good f.now × Linked a.now.graph }
    ensures { OnlyListed copies.old copies.new }
{
    copies.count = 0;
    for i in 0..a.graph.norder {
        let b = a.graph.order[i];
        if (b.id as usize) < BLOCKS && !waits.waits_at(b) {
            part_at(f, a, roles, b, copies, ends);
        }
    }
}
