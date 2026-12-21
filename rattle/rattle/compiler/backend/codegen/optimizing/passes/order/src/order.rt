// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of the blocks. It is a search: the jumps are right for any order that starts at the
//! entry, and the layout's `verify` finds a jump to a block that is left out.
//!
//! Blocks are joined into chains, each block falling into the next, the deepest loops first. What
//! seldom runs comes after the rest, so that it takes no room in the cache's lines.

ghost { from Rattle.block_order.specs.Ordered use Chained, Joins, Unseen };
ghost {
  from Rattle.block_order.specs.Shape use EndGoes, OrderFits, Shaped, link_of, next_of, row_of
};
ghost { from Rattle.wide_low.specs.Edges use edge_count };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::{counted, graph};
use ids::{ENTRY, Label};
use low_func::target::{Asks, FuncOf, Machine, Odds};
use low_func::{regs, rows};
use wide_low::{BLOCKS, Func, Inst, Term};

#[derive(Clone, Copy)]
pub enum Link {
    End,
    To { block: Label },
}

/// A block whose last `done` edges have been followed.
#[derive(Clone, Copy)]
pub struct Visit {
    pub block: Label,
    pub done: u32,
}

/// The parts of a function's code, in order.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Part {
    Main,
    Aside,
    Seldom,
    Unseen,
    Cold,
}

#[derive(Drop)]
pub struct Order {
    pub blocks: [Label; BLOCKS],
    pub len: usize,
    /// The block can only trap.
    pub cold: [bool; BLOCKS],
    /// A likely path reaches the block.
    pub likely: [bool; BLOCKS],
    /// The blocks that the entry reaches, in the order in which the walk leaves them.
    pub post: [Label; BLOCKS],
    pub npost: usize,
    pub seen: [bool; BLOCKS],
    pub stack: [Visit; BLOCKS],
    pub next: [Link; BLOCKS],
    pub is_head: [bool; BLOCKS],
    /// For the first block of a chain the last, and for the last the first.
    pub other_end: [Label; BLOCKS],
    /// Each path to the block takes an edge that `turns_aside`.
    pub aside: [bool; BLOCKS],
    /// How many edges come in, up to 255.
    ways_in: [u8; BLOCKS],
    /// How often each block ran in training, in steps of `counted`, where `is_known`.
    counts: [u8; BLOCKS],
    /// How many counts wait for the next search.
    given: usize,
    is_known: bool,
}

impl Order {
    /// Has the next search go by these counts, if they are as many as the blocks.
    pub fn take_counts(&mut self, counts: &[u8]) {
        self.given = counts.len();
        for b in 0..counts.len().min(BLOCKS) {
            self.counts[b] = counts[b];
        }
    }

    fn part(&self, block: Label) -> Part
        requires { block.id < BLOCKS }
    {
        if self.cold[block.id as usize] {
            Part::Cold
        } else if self.is_known {
            counted::part(self.counts[block.id as usize])
        } else if self.aside[block.id as usize] {
            Part::Aside
        } else {
            Part::Main
        }
    }

    /// The entry comes first, however often it runs.
    fn lie_apart(&self, from: Label, to: Label) -> bool
        requires { (from.id < BLOCKS) × (to.id < BLOCKS) }
    {
        if self.is_known {
            from.id != ENTRY.id && self.part(from) != self.part(to)
        } else {
            self.aside[from.id as usize] != self.aside[to.id as usize]
        }
    }

    /// How often the branch that ends `test` went to `to`, as a turn. With no counts, any turn suits.
    fn weight(&self, test: Label, to: Label, other: Label) -> u32
        requires { (test.id < BLOCKS) × (to.id < BLOCKS) × (other.id < BLOCKS) }
    {
        if !self.is_known {
            return u32::MAX;
        }
        let count = self.counts[test.id as usize];
        counted::weight(count, self.way(to), self.way(other)) as u32 + 1
    }

    fn way(&self, block: Label) -> counted::Way
        requires { block.id < BLOCKS }
    {
        counted::Way {
            count: self.counts[block.id as usize],
            is_alone: self.ways_in[block.id as usize] < 2,
        }
    }

    /// Stops where the order is full, which only a cycle of links can cause.
    fn place_chain(&mut self, head: Label)
        requires { (n : ℕ) × Chained n self.old × (head.id < n) }
        ensures {
            ((n : ℕ) → Chained n self.old → Chained n self.new) × (self.new.npost ≡ self.old.npost)
        }
    {
        let mut link = Link::To { block: head };
        while let Link::To { block } = link {
            if self.len == BLOCKS {
                return;
            }
            self.blocks[self.len] = block;
            self.len += 1;
            link = self.next[block.id as usize];
        }
    }

    fn place_chains(&mut self, part: Part)
        requires { ((n : ℕ) × Chained n self.old) × (0 < self.old.npost) }
        ensures {
            ((n : ℕ) → Chained n self.old → Chained n self.new) × (self.new.npost ≡ self.old.npost)
        }
    {
        // The last row is the entry, which is already placed.
        let mut k = self.npost - 1;
        while k > 0 {
            k -= 1;
            let head = self.post[k];
            if self.is_head[head.id as usize] && self.part(head) == part {
                self.place_chain(head);
            }
        }
    }

    /// The block that follows the one at this position.
    pub fn after(&self, position: usize) -> Link
        requires { (position < self.now.len) × (self.now.len ≤ BLOCKS) }
        ensures { link_of result ≡ next_of self.now position }
    {
        if position + 1 < self.len {
            Link::To {
                block: self.blocks[position + 1],
            }
        } else {
            Link::End
        }
    }
}

fn reset<O, C>(f: &Func<O, C>, o: &mut Order)
    requires { Shaped f.now }
    ensures { Chained f.now.nblocks o.new × (o.new.npost ≡ 0) × Unseen f.now.nblocks o.new }
{
    for b in 0..f.nblocks {
        o.cold[b] = false;
        o.likely[b] = false;
        o.aside[b] = true;
        o.ways_in[b] = 0;
        o.seen[b] = false;
        o.next[b] = Link::End;
        o.is_head[b] = true;
        o.other_end[b] = Label { id: b as u32 };
    }
    o.npost = 0;
    o.len = 0;
    o.is_known = o.given == f.nblocks;
    o.given = 0;
}

fn only_traps<O, C>(f: &Func<O, C>, o: &Order, block: Label) -> bool
    requires { Shaped f.now × (block.id < f.now.nblocks) }
{
    let term = &rows::block(f, block.id as usize).term;
    if let Term::Ret = *term {
        return false;
    }
    for k in 0..regs::edges(term) {
        if !o.cold[graph::edge(f, term, k).id as usize] {
            return false;
        }
    }
    true
}

/// The last edge is followed first, so that read backwards `post` has the first edge's blocks
/// first.
fn walk<O, C>(f: &Func<O, C>, o: &mut Order)
    requires {
        Shaped f.now × Chained f.now.nblocks o.old × (o.old.npost ≡ 0) × Unseen f.now.nblocks o.old
    }
    ensures { Chained f.now.nblocks o.new × (0 < o.new.npost) }
{
    let mut top = 1;
    o.stack[0] = Visit {
        block: ENTRY,
        done: 0,
    };
    o.seen[0] = true;
    while top > 0 {
        let Visit { block, done } = o.stack[top - 1];
        let term = &rows::block(f, block.id as usize).term;
        let edges = regs::edges(term);
        if done < edges {
            o.stack[top - 1].done += 1;
            let to = graph::edge(f, term, edges - 1 - done);
            if !o.seen[to.id as usize] {
                o.seen[to.id as usize] = true;
                o.stack[top] = Visit { block: to, done: 0 };
                top += 1;
            }
        } else {
            if only_traps(f, o, block) {
                o.cold[block.id as usize] = true;
            }
            o.post[o.npost] = block;
            o.npost += 1;
            top -= 1;
        }
    }
}

fn returns<O, C>(f: &Func<O, C>, block: Label) -> bool
    requires { Shaped f.now × (block.id < f.now.nblocks) }
{
    let term = &rows::block(f, block.id as usize).term;
    if let Term::Ret = *term { true } else { false }
}

/// Whether the block returns, or jumps to one that does.
fn leaves<O, C>(f: &Func<O, C>, block: Label) -> bool
    requires { Shaped f.now × (block.id < f.now.nblocks) }
{
    let term = &rows::block(f, block.id as usize).term;
    match *term {
        Term::Jmp { .. } => returns(f, graph::edge(f, term, 0)),
        _ => returns(f, block),
    }
}

fn starts_with_constant<M: Odds>(f: &FuncOf<M>, block: Label) -> bool
    requires { Shaped f.now × (block.id < f.now.nblocks) }
{
    let insts = rows::block(f, block.id as usize).insts;
    if insts.len == 0 {
        return false;
    }
    match *rows::inst(f, insts.first as usize) {
        Inst::Op { op } => match M::constant(op) {
            Some(_) => true,
            None => M::clears(op),
        },
        _ => false,
    }
}

fn calls<O, C>(f: &Func<O, C>, block: Label) -> bool
    requires { Shaped f.now × (block.id < f.now.nblocks) }
{
    let insts = rows::block(f, block.id as usize).insts;
    for k in 0..insts.len {
        if let Inst::Call { .. } = *rows::inst(f, (insts.first + k) as usize) {
            return true;
        }
    }
    false
}

fn heat_of<O, C>(f: &Func<O, C>, block: Label) -> u8
    requires { block.id < BLOCKS }
    ensures { result ≤ 128 }
{
    graph::heat(rows::block(f, block.id as usize).depth)
}

/// What the branch on `cond` at the block's end asks. A range is no limit.
fn asked<M: Odds>(f: &FuncOf<M>, block: Label, cond: M::Cond) -> Asks
    requires { Shaped f.now × (block.id < f.now.nblocks) }
{
    let insts = rows::block(f, block.id as usize).insts;
    if insts.len == 0 {
        return Asks::Other;
    }
    let end = (insts.first + insts.len) as usize;
    let Inst::Op { op } = *rows::inst(f, end - 1) else {
        return Asks::Other;
    };
    let asks = M::asks(op, cond);
    if insts.len > 1 && matches!(asks, Asks::Usual | Asks::Unusual) {
        if let Inst::Op { op: before } = *rows::inst(f, end - 2) {
            if M::offsets(before, op) {
                return Asks::Other;
            }
        }
    }
    asks
}

fn asks_one<M: Odds>(f: &FuncOf<M>, block: Label, cond: M::Cond) -> bool
    requires { Shaped f.now × (block.id < f.now.nblocks) }
{
    let insts = rows::block(f, block.id as usize).insts;
    if insts.len == 0 {
        return false;
    }
    match *rows::inst(f, (insts.first + insts.len) as usize - 1) {
        Inst::Op { op } => M::asks_one(Some(op), cond).is_some(),
        _ => false,
    }
}

/// Whether the nth edge is thought the less likely of two: a function seldom returns early, a taken
/// edge to a block that starts with a constant is often a guard's, two numbers seldom match, and
/// most values are usual, unless the function is done with them at once. A call for a tag is as
/// allocation took it.
fn is_rare<M: Odds>(f: &FuncOf<M>, o: &Order, from: Label, nth: u32) -> bool
    requires {
        Shaped f.now × (from.id < f.now.nblocks) × (nth < edge_count (row_of f.now from.id).term)
    }
{
    let b = rows::block(f, from.id as usize);
    let term = &b.term;
    let cond = match *term {
        Term::Jcc { cond, .. } => cond,
        Term::JccEither { first, .. } => first,
        _ => return false,
    };
    let to = graph::edge(f, term, nth);
    let other = graph::edge(f, term, 1 - nth);
    if o.cold[other.id as usize] {
        return false;
    }
    if returns(f, to) != returns(f, other) {
        return returns(f, to);
    }
    if nth == 0 && heat_of(f, to) == heat_of(f, other) && starts_with_constant::<M>(f, to) {
        return true;
    }
    let is_usual_call = calls(f, to) && !graph::is_rare(rows::block(f, to.id as usize).depth);
    match asked::<M>(f, from, cond) {
        Asks::Equal | Asks::Unequal if is_usual_call && asks_one::<M>(f, from, cond) => false,
        Asks::Equal | Asks::Same => nth == 0,
        Asks::Unequal | Asks::Different => nth == 1,
        Asks::Unusual => nth == 0 && !leaves(f, other),
        Asks::Usual => nth == 1 && !leaves(f, other),
        Asks::Other => false,
    }
}

/// Whether the nth edge is thought so rare that its code belongs after the rest: a value is
/// unusual, or two words match and a slow way follows, as when a list is full. A loop's test is
/// no such guard, nor is one whose other edge leaves at once. In a loop only slow ways turn aside.
fn turns_aside<M: Odds>(f: &FuncOf<M>, o: &Order, from: Label, nth: u32) -> bool
    requires {
        Shaped f.now × (from.id < f.now.nblocks) × (nth < edge_count (row_of f.now from.id).term)
    }
{
    let b = rows::block(f, from.id as usize);
    let term = &b.term;
    let Term::Jcc { cond, .. } = *term else {
        return false;
    };
    let to = graph::edge(f, term, nth);
    let other = graph::edge(f, term, 1 - nth);
    let depth = rows::block(f, to.id as usize).depth;
    let least = depth.min(rows::block(f, other.id as usize).depth);
    if o.cold[other.id as usize]
        || leaves(f, other)
        || graph::loops(least) < graph::loops(b.depth)
    {
        return false;
    }
    let is_slow = graph::is_rare(depth) || calls(f, to);
    let may_go = is_slow || graph::loops(b.depth) == 0;
    match asked::<M>(f, from, cond) {
        Asks::Unusual => nth == 0 && may_go,
        Asks::Usual => nth == 1 && may_go,
        Asks::Same => nth == 0 && is_slow,
        Asks::Different => nth == 1 && is_slow,
        Asks::Equal | Asks::Unequal | Asks::Other => false,
    }
}

/// An estimate of how often a block runs: by heat first, then by whether it is likely.
pub fn rank<O, C>(f: &Func<O, C>, o: &Order, block: Label) -> u32
    requires { block.id < BLOCKS }
    ensures { result ≤ 512 }
{
    let b = block.id as usize;
    if o.cold[b] {
        0
    } else {
        2 * heat_of(f, block) as u32 + 1 + o.likely[b] as u32
    }
}

/// The round in which a block is joined: the higher, the sooner.
fn turn<O, C>(f: &Func<O, C>, o: &Order, block: Label) -> u32
    requires { block.id < BLOCKS }
    ensures { result ≤ 512 }
{
    let b = block.id as usize;
    if o.is_known && !o.cold[b] {
        o.counts[b] as u32 + 1
    } else {
        rank(f, o, block)
    }
}

/// An edge into or out of a loop starts a likely path. Also finds what doesn't lie aside.
fn mark_likely<M: Odds>(f: &FuncOf<M>, o: &mut Order)
    requires { Shaped f.now × Chained f.now.nblocks o.old }
    ensures { Chained f.now.nblocks o.new × (o.new.npost ≡ o.old.npost) }
{
    let mut k = o.npost;
    o.likely[ENTRY.id as usize] = true;
    o.aside[ENTRY.id as usize] = false;
    while k > 0 {
        k -= 1;
        let from = o.post[k];
        let b = rows::block(f, from.id as usize);
        for nth in 0..regs::edges(&b.term) {
            let to = graph::edge(f, &b.term, nth);
            let continues = o.likely[from.id as usize] && !is_rare::<M>(f, o, from, nth);
            let enters = heat_of(f, to) != graph::heat(b.depth);
            let stays = !o.aside[from.id as usize] && !turns_aside::<M>(f, o, from, nth);
            o.likely[to.id as usize] |= continues || enters;
            o.aside[to.id as usize] &= !stays;
            o.ways_in[to.id as usize] = o.ways_in[to.id as usize].saturating_add(1);
        }
    }
}

/// Makes `from`, the last of its chain, fall into `to`, where `to` starts another chain, is ranked
/// `least` or higher and lies on the same side.
fn join<O, C>(f: &Func<O, C>, o: &mut Order, from: Label, to: Label, least: u32) -> bool
    requires { (n : ℕ) × Joins n o.old from to }
    ensures { ((n : ℕ) → Joins n o.old from to → Chained n o.new) × (o.new.npost ≡ o.old.npost) }
{
    let head = o.other_end[from.id as usize];
    if o.lie_apart(from, to) {
        return false;
    }
    if turn(f, o, to) < least
        || !o.is_head[to.id as usize]
        || to.id == ENTRY.id
        || to.id == head.id
    {
        return false;
    }
    let tail = o.other_end[to.id as usize];
    o.next[from.id as usize] = Link::To { block: to };
    o.is_head[to.id as usize] = false;
    o.other_end[head.id as usize] = tail;
    o.other_end[tail.id as usize] = head;
    true
}

/// Which edges a round of joining looks at.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Round {
    Jumps,
    Branches,
    /// The branch of a small block, as it will stand in a block that jumps to it.
    Copies,
}

/// Each block comes with the turn from which on the edge to it may be joined.
fn join_either<O, C>(
    f: &Func<O, C>,
    o: &mut Order,
    from: Label,
    first: (Label, u32),
    second: (Label, u32),
    least: u32,
)
    requires { (n : ℕ) × Joins n o.old from first.0 × (second.0.id < n) }
    ensures {
        ((n : ℕ) → Joins n o.old from first.0 → second.0.id < n → Chained n o.new)
        × (o.new.npost ≡ o.old.npost)
    }
{
    if first.1 < least {
        return;
    }
    if join(f, o, from, first.0, least) {
        return;
    }
    if second.1 >= least {
        join(f, o, from, second.0, least);
    }
}

/// Tries first to fall into the edge on which the test fails, since a test often guards against a
/// rare case, unless the other edge ran more often.
fn join_branch<O, C>(f: &Func<O, C>, o: &mut Order, from: Label, term: &Term<C>, least: u32)
    requires {
        Shaped f.now
        × Chained f.now.nblocks o.old
        × (from.id < f.now.nblocks)
        × EndGoes f.now term.now
    }
    ensures { Chained f.now.nblocks o.new × (o.new.npost ≡ o.old.npost) }
{
    match *term {
        Term::Jcc { .. } | Term::JccEither { .. } => {
            let (yes, no) = (graph::edge(f, term, 0), graph::edge(f, term, 1));
            let (to_yes, to_no) = (o.weight(from, yes, no), o.weight(from, no, yes));
            if to_yes > to_no {
                join_either(f, o, from, (yes, to_yes), (no, to_no), least);
            } else {
                join_either(f, o, from, (no, to_no), (yes, to_yes), least);
            }
        }
        _ => {}
    }
}

fn join_block<O, C>(f: &Func<O, C>, o: &mut Order, from: Label, round: Round, least: u32)
    requires { Shaped f.now × Chained f.now.nblocks o.old × (from.id < f.now.nblocks) }
    ensures { Chained f.now.nblocks o.new × (o.new.npost ≡ o.old.npost) }
{
    let term = &rows::block(f, from.id as usize).term;
    match round {
        Round::Branches => join_branch(f, o, from, term, least),
        Round::Jumps => {
            if let Term::Jmp { to } = *term {
                join(f, o, from, graph::jump_target(f, to), least);
            }
        }
        Round::Copies => {
            if let Term::Jmp { to } = *term {
                let to = graph::jump_target(f, to);
                if graph::can_duplicate(f, to) {
                    join_branch(f, o, from, &rows::block(f, to.id as usize).term, least);
                }
            }
        }
    }
}

/// Joins along edges with both ends ranked `least` or higher. Only a cold block falls into a cold
/// one.
fn join_all<O, C>(f: &Func<O, C>, o: &mut Order, round: Round, least: u32)
    requires { Shaped f.now × Chained f.now.nblocks o.old }
    ensures { Chained f.now.nblocks o.new × (o.new.npost ≡ o.old.npost) }
{
    let mut k = o.npost;
    while k > 0 {
        k -= 1;
        let from = o.post[k];
        let own = turn(f, o, from);
        if let Link::End = o.next[from.id as usize] {
            if own >= least && (least > 0 || own == 0) {
                join_block(f, o, from, round, least);
            }
        }
    }
}

fn highest_rank<O, C>(f: &Func<O, C>, o: &Order) -> u32
    requires { (n : ℕ) × Chained n o.now }
    ensures { result ≤ 512 }
{
    let mut highest = 0;
    for k in 0..o.npost {
        let own = turn(f, o, o.post[k]);
        if own > highest {
            highest = own;
        }
    }
    highest
}

pub fn search<M: Odds>(f: &FuncOf<M>, o: &mut Order)
    requires { Shaped f.now }
{
    reset(f, o);
    walk(f, o);
    mark_likely::<M>(f, o);
    let mut above = highest_rank(f, o) + 1;
    while above > 0 {
        above -= 1;
        join_all(f, o, Round::Jumps, above);
        join_all(f, o, Round::Branches, above);
        join_all(f, o, Round::Copies, above);
    }
    o.place_chain(ENTRY);
    o.place_chains(Part::Main);
    o.place_chains(Part::Aside);
    o.place_chains(Part::Seldom);
    o.place_chains(Part::Unseen);
    o.place_chains(Part::Cold);
}

/// Whether the order starts at the entry and names only blocks of the function.
pub fn fits<O, C>(f: &Func<O, C>, order: &Order) -> bool
    ensures { T result → OrderFits f.now order.now }
{
    if order.len == 0 || order.len > BLOCKS || order.blocks[0].id != ENTRY.id {
        return false;
    }
    for k in 0..order.len {
        if order.blocks[k].id as usize >= f.nblocks {
            return false;
        }
    }
    true
}
