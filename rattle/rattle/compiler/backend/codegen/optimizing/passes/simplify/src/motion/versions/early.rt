// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A load in a short arm of a loop's branch, of a part of a word that was read or written before
//! the loop, as the second key of a pivot is. The word is loaded before the branch, the next walk
//! takes the part from it, and the branch can be flattened.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::blocks::{rows_of, write_memory};
use crate::motion::versions::abreast::{Search, hand_on, place_of, way_in};
use crate::motion::versions::plan::{Claim, Fact, Place, Plan};
use ids::{Class, Label, Run};
use machine::Width;
use mid::{Addr, Func, Index, Inst, Term};
use mid_flow::loops::Within as Around;
use mid_func::build;
use mid_func::operand::same_start;
use support::word;

/// The most loads that rise in a function, rows of an arm, blocks above it that are passed, and
/// ways into the block before which the word is loaded.
const MOST: usize = 8;

const MAX_ROWS: u32 = 6;

const MAX_CLIMB: u32 = 3;

const MAX_WAYS: u32 = 4;

/// How many blocks above a loop are read, how many rows of each, and how often the facts go round.
const MAX_ABOVE: u32 = 8;

const MAX_BEHIND: u32 = 24;

const MAX_ROUNDS: u32 = 6;

/// The word at `at` is loaded on the ways into the block.
#[derive(Clone, Copy)]
struct Early {
    before: Label,
    w: Width,
    at: Addr,
}

#[derive(Drop)]
pub struct Found {
    all: [Option<Early>; MOST],
    len: usize,
}

/// The access among the block's last rows that covers the load.
fn covering(f: &Func, b: Label, w: Width, at: Addr) -> Option<(Width, Addr)>
    requires { Good f.now }
{
    let rows = rows_of(f, b);
    let end = rows.first + rows.len;
    for row in end - rows.len.min(MAX_BEHIND)..end {
        let line = f.insts[row as usize];
        if let Inst::Load { w: own, addr, .. } | Inst::Store { w: own, addr, .. } = line {
            let from = at.disp as i64 - addr.disp as i64;
            let fits = 0 <= from && from + word::bytes(w) as i64 <= word::bytes(own) as i64;
            if fits && same_start(addr, at) {
                return Some((own, addr));
            }
        }
    }
    None
}

fn covering_above(s: &Search, head: Label, w: Width, at: Addr) -> Option<(Width, Addr)>
    requires { Good s.now.f.now }
{
    let mut b = head;
    for counter in 0..MAX_ABOVE {
        b = *s.a.dom.idom.get(b.id as usize)?;
        if let Some(found) = covering(s.f, b, w, at) {
            return Some(found);
        }
    }
    None
}

/// The first block above the arm to which several ways lead, if none between writes memory.
fn top_of(s: &Search, arm: Label) -> Option<Label>
    requires { Good s.now.f.now × (arm.id < BLOCKS) }
{
    let mut b = arm;
    for counter in 0..MAX_CLIMB {
        b = way_in(s, b, 0);
        if b.id as usize >= s.f.nblocks || write_memory(s.f, rows_of(s.f, b)) {
            return None;
        }
        let ways = s.a.graph.npreds(b);
        if ways > 1 {
            return (ways <= MAX_WAYS).then_some(b);
        }
    }
    None
}

/// Whether the block is a short arm of a test in the loop, and both arms give a flag.
fn is_arm(s: &Search, head: Label, b: Label) -> bool
    requires { Good s.now.f.now × (b.id < s.now.f.now.nblocks) }
{
    let rows = rows_of(s.f, b);
    let term = s.f.blocks[b.id as usize].term;
    let Term::Jump { to } = term else {
        return false;
    };
    if rows.len > MAX_ROWS
        || to.id == head.id
        || s.a.graph.npreds(b) != 1
        || write_memory(s.f, rows)
    {
        return false;
    }
    let above = s.f.blocks.get(way_in(s, b, 0).id as usize);
    let Some(Term::Branch { yes, no, .. }) = above.map(|block| block.term) else {
        return false;
    };
    only_flags(s.f, if yes.id == b.id { no } else { yes }, to) && sets_flag(s.f, rows)
}

/// Whether the rows give the outcome of a test.
fn sets_flag(f: &Func, rows: Run) -> bool
    requires { Good f.now × Within_ rows f.now.ninsts }
{
    for row in rows.first..rows.first + rows.len {
        let line = f.insts[row as usize];
        if let Inst::Set { .. } = line {
            return true;
        }
    }
    false
}

/// Whether the block gives a flag on the way to the join, and touches no memory.
fn only_flags(f: &Func, b: Label, join: Label) -> bool
    requires { Good f.now }
{
    let rows = rows_of(f, b);
    for row in rows.first..rows.first + rows.len {
        let line = f.insts[row as usize];
        if !matches!(line, Inst::Set { .. } | Inst::Move { .. } | Inst::Nop) {
            return false;
        }
    }
    let term = f.blocks.get(b.id as usize).map(|block| block.term);
    matches!(term, Some(Term::Jump { to }) if to.id == join.id)
}

/// The word that was met before the loop and covers a load of the block.
fn met_before(s: &Search, head: Label, b: Label) -> Option<(Width, Addr)>
    requires { Good s.now.f.now }
{
    let rows = rows_of(s.f, b);
    for row in rows.first..rows.first + rows.len.min(MAX_ROWS) {
        let line = s.f.insts[row as usize];
        if let Inst::Load { w, addr, .. } = line
            && let Index::None = addr.index
            && let Some(word) = covering_above(s, head, w, addr)
        {
            return Some(word);
        }
    }
    None
}

pub fn find(s: &Search) -> Found
    requires { Good s.now.f.now }
{
    let mut found = Found {
        all: [None; MOST],
        len: 0,
    };
    for b in 0..s.f.nblocks {
        if s.a.loops.depth[b] > 0 && found.len < MOST {
            found.add_arm(s, Label { id: b as u32 });
        }
    }
    found
}

/// Has the ways from the block to `old` lead to `new`.
fn turn(out: &mut Func, from: Label, old: Label, new: Label)
    requires { Sized out.old }
    ensures { Sized out.new }
{
    if from.id as usize >= out.nblocks {
        return;
    }
    let other = |to: Label| if to.id == old.id { new } else { to };
    let term = out.blocks[from.id as usize].term;
    out.blocks[from.id as usize].term = match term {
        Term::Jump { to } => Term::Jump { to: other(to) },
        Term::Branch { test, yes, no } => Term::Branch {
            test,
            yes: other(yes),
            no: other(no),
        },
        _ => term,
    };
}

impl Found {
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn add(&mut self, before: Label, word: Option<(Width, Addr)>) {
        if let Some((w, at)) = word
            && self.len < MOST
        {
            self.all[self.len] = Some(Early { before, w, at });
            self.len += 1;
        }
    }

    /// Adds the word that the arm reads, and that of the test above it, which a tie may lead to.
    fn add_arm(&mut self, s: &Search, arm: Label)
        requires { Good s.now.f.now × (arm.id < s.now.f.now.nblocks) }
    {
        let Around::Loop { head } = s.a.loops.innermost(arm) else {
            return;
        };
        if !is_arm(s, head, arm) {
            return;
        }
        let (Some(word), Some(before)) = (met_before(s, head, arm), top_of(s, arm)) else {
            return;
        };
        self.add(before, Some(word));
        let above = way_in(s, arm, 0);
        if above.id != before.id {
            self.add(before, met_before(s, head, above));
        }
    }

    /// Loads the words that may be read before the block.
    fn load(&self, out: &mut Func, before: Label, mask: u64)
        requires { Sized out.old }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        for k in 0..MOST {
            if let Some(Early { before: b, w, at }) = self.all[k]
                && b.id == before.id
                && mask >> k & 1 == 1
            {
                let (addr, dst) = (at, build::fresh(out, Class::Int));
                build::push(out, Inst::Load { w, dst, addr });
            }
        }
    }

    /// Claims each word for each block but the first, and cuts the claims down to what holds.
    fn settle(&self, s: &Search, plan: &mut Plan) -> bool
        requires { Good s.now.f.now × Analyzed s.now.a.now s.now.f.now }
    {
        for k in 0..MOST {
            plan.facts[k] = match self.all[k] {
                Some(Early { w, at, .. }) => Fact::Readable { w, at },
                None => Fact::Nothing,
            };
        }
        let set = Run {
            first: 0,
            len: MOST as u32,
        };
        for b in 0..s.f.nblocks {
            plan.claims[b] = Claim {
                place: place_of(s, Label { id: b as u32 }),
                set,
                mask: if b == 0 { 0 } else { (1 << MOST) - 1 },
                measures: None,
            };
        }
        for counter in 0..MAX_ROUNDS {
            let mut took = false;
            for i in 0..s.a.graph.norder {
                took |= hand_on(s, plan, set, s.a.graph.order[i]);
            }
            if !took {
                return true;
            }
        }
        false
    }

    /// Puts the loads in `out`, a copy of the function. Returns whether it put any.
    pub fn write(&self, s: &Search, out: &mut Func, plan: &mut Plan) -> bool
        requires { Good s.now.f.now × Analyzed s.now.a.now s.now.f.now × Sized out.old }
        ensures { Sized out.new }
    {
        if !self.settle(s, plan) {
            return false;
        }
        let mut any = false;
        for k in 0..MOST {
            if let Some(early) = self.all[k] {
                any |= put(s, out, plan, self, early.before, k);
            }
        }
        any
    }
}

/// Puts a block that loads the words on the ways into the block, if word `k` may be read there and
/// no such block stands there yet.
fn put(s: &Search, out: &mut Func, plan: &mut Plan, found: &Found, to: Label, k: usize) -> bool
    requires { Good s.now.f.now × Sized out.old × (k < 8) }
    ensures { Sized out.new }
{
    if to.id as usize >= s.f.nblocks {
        return false;
    }
    let claim = plan.claims[to.id as usize];
    if claim.mask >> k & 1 == 0 || !is_reached(s, out, to) {
        return false;
    }
    let new = build::label(out);
    build::start(out, new);
    found.load(out, to, claim.mask);
    build::end(out, new, Term::Jump { to });
    for way in 0..s.a.graph.npreds(to) {
        turn(out, way_in(s, to, way), to, new);
    }
    let place = Place::Before { block: to };
    plan.claims[new.id as usize] = Claim { place, ..claim };
    true
}

/// Whether the first way into the block still leads there.
fn is_reached(s: &Search, out: &Func, to: Label) -> bool
    requires { to.id < BLOCKS }
{
    let from = out.blocks.get(way_in(s, to, 0).id as usize);
    match from.map(|block| block.term) {
        Some(Term::Jump { to: next }) => next.id == to.id,
        Some(Term::Branch { yes, no, .. }) => yes.id == to.id || no.id == to.id,
        _ => false,
    }
}
