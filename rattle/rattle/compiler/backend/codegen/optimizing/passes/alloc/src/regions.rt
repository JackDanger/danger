// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tree of regions over the blocks: loops, what follows them, and arms and joins that call or
//! loop. A bundle that is split is in its register, or in its slot, for a whole region. The tree
//! follows the dominators.

ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

use crate::graph::{Graph, row};
use crate::order;
use ids::{ENTRY, Label};
use wide_low::BLOCKS;

/// A row of the table of regions. Region 0 holds the entry.
#[derive(Clone, Copy)]
pub struct Region {
    pub row: u32,
}

pub const OUTERMOST: Region = Region { row: 0 };

/// Where a bundle changes places on the way into a region.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Door {
    /// The block starts no region.
    None,
    /// At the start of the region's first block.
    Start,
    /// At the end of each block outside that leads to the head of a loop.
    Edges,
}

/// How many times a frequency may be halved.
const MAX_HALVINGS: u32 = 12;

/// The frequency of the entry.
pub const ENTRY_FREQUENCY: u64 = 1 << MAX_HALVINGS;

/// The frequency of a block that always runs in the deepest loop that counts.
const MAX_FREQUENCY: u64 = 1 << 30;

/// An arm that must call is thought rare only if it dominates no more blocks than this, since a
/// longer arm is likely the main path. This is a guess, as are the next three.
const MAX_RARE_BLOCKS: u32 = 40;

/// A rare arm runs once in two to the power of this many tests.
const RARE: u32 = 4;

/// The arm with far fewer blocks runs once in two to the power of this, and one arm of many at most
/// as often.
const SMALL: u32 = 2;

/// An arm is likely the main path if it has this many times the blocks of the other, or, where the
/// other way leads to a join, this many blocks.
const MAIN_PATH_BLOCKS: u32 = 4;

/// What lies in the blocks that a block dominates.
#[derive(Clone, Copy)]
pub struct Below {
    pub blocks: u32,
    pub calls: bool,
    pub loops: bool,
    /// Every way on from the block within its loop comes to a call, unless a guard fails.
    pub must_call: bool,
    /// Every way on from the block ends in a trap.
    pub must_trap: bool,
}

impl Below {
    /// Whether it looks like an exception. One that is long, or has a loop, is likely the main path.
    fn is_slow_way(self) -> bool {
        self.must_call && !self.loops && self.blocks <= MAX_RARE_BLOCKS
    }
}

const LEAF: Below = Below {
    blocks: 1,
    calls: false,
    loops: false,
    must_call: false,
    must_trap: false,
};

#[derive(Clone, Copy)]
pub struct Place {
    pub region: Region,
    pub door: Door,
    pub frequency: u64,
    /// The block lies in an arm that is thought rare within its loop.
    pub is_rare: bool,
    /// The frequency without what the loops round the block add.
    pub share: u64,
    /// Of a block in a loop, the nearest dominator that lies in fewer loops.
    pub outside: Label,
    /// The depth that the block has after allocation.
    pub depth: u8,
}

const UNREACHED: Place = Place {
    region: OUTERMOST,
    door: Door::None,
    frequency: 1,
    is_rare: false,
    share: ENTRY_FREQUENCY,
    outside: ENTRY,
    depth: 1,
};

/// Where a block lies among loops.
#[derive(Clone, Copy)]
pub struct Nest {
    /// The head of the innermost loop round the block, or round the loop that it heads.
    pub head: Label,
    /// Of a head, the depth of the deepest block in its loop.
    pub deepest: u8,
}

#[derive(Drop)]
pub struct Regions {
    pub places: [Place; BLOCKS],
    /// A parent has a lower number than its children. Region 0 is its own parent.
    pub parents: [Region; BLOCKS],
    pub len: u32,
    pub below: [Below; BLOCKS],
    /// What the edges that go forward bring to the block's share.
    pub brought: [u64; BLOCKS],
    pub nests: [Nest; BLOCKS],
}

impl Region {
    /// The row, cut to the table's size.
    pub fn at(self) -> usize
        ensures { result < BLOCKS }
    {
        self.row as usize % BLOCKS
    }
}

impl Place {
    pub fn opens_at_start(&self) -> bool {
        match self.door {
            Door::Start => true,
            Door::None | Door::Edges => false,
        }
    }
}

/// Whether the block is rare, where it halves the frequency of its test `more` times: it starts
/// an arm that must call, or the much smaller arm of a test just after a call, as an error's
/// arm is, or it lies below a rare block.
fn is_rare(g: &Graph, block: Label, more: u32, above: &Place) -> bool {
    let node = g.node(block);
    let test = g.node(node.idom);
    let is_aside = more == SMALL && test.calls && test.succs.len == 2;
    let is_level = !node.is_head && node.depth == test.depth;
    (more >= RARE && test.succs.len == 2) || is_aside || (above.is_rare && is_level)
}

/// Whether a loop takes the arm where a word is not 0. A pointer or a count that a loop tests is
/// seldom 0, so the arm is not rare though it calls.
fn finds_something(g: &Graph, arm: Label) -> bool {
    let node = g.node(arm);
    match g.node(node.idom).if_nonzero {
        Some(to) => to.id == arm.id && node.depth > 0,
        None => false,
    }
}

/// Layout puts a rare arm after the code round it, so the depth tells it from the rest.
fn depth_after(depth: u8, is_rare: bool) -> u8 {
    2 * depth.min(127) + !is_rare as u8
}

fn counted_frequency(count: u32, entry: u32) -> u64
    requires { (count < 256) × (entry < 256) }
{
    if count == 0 {
        return 1;
    }
    1 << (count + MAX_HALVINGS).saturating_sub(entry).min(30)
}

/// A block that ran four times as often as the entry counts as one in a loop.
fn counted_depth(count: u32, entry: u32) -> u8
    requires { (count < 256) × (entry < 256) }
{
    if count == 0 || count + RARE < entry {
        return 0;
    }
    depth_after(((count + 1).saturating_sub(entry) / 3) as u8, false)
}

impl Regions {
    /// Puts the blocks in one region.
    pub fn clear(&mut self, nblocks: usize)
        requires { nblocks ≤ BLOCKS }
    {
        for b in 0..nblocks {
            self.places[b] = UNREACHED;
            self.below[b] = LEAF;
            self.brought[b] = 0;
        }
        self.parents[0] = OUTERMOST;
        self.len = 1;
    }

    pub fn place(&self, block: Label) -> &Place {
        &self.places[row(block)]
    }

    /// How often the block is thought to run, where the entry runs `ENTRY_FREQUENCY` times.
    pub fn frequency(&self, block: Label) -> u64
        ensures { result ≤ 2 ^ 30 }
    {
        self.place(block).frequency.min(MAX_FREQUENCY)
    }

    pub fn parent(&self, region: Region) -> Region {
        self.parents[region.at()]
    }

    /// The region whose places a bundle must have at the end of a block that leads to this one.
    pub fn on_arrival(&self, block: Label) -> Region {
        let place = self.place(block);
        if place.opens_at_start() {
            self.parent(place.region)
        } else {
            place.region
        }
    }

    fn comes_to_call(&self, g: &Graph, block: Label) -> bool {
        let node = g.node(block);
        let mut goes_on = false;
        for k in 0..node.succs.len {
            let to = g.succ(block, k);
            let next = g.node(to);
            if next.depth >= node.depth && !self.below[row(to)].must_trap && !next.gives_up {
                if !self.below[row(to)].must_call {
                    return false;
                }
                goes_on = true;
            }
        }
        goes_on
    }

    fn comes_to_trap(&self, g: &Graph, block: Label) -> bool {
        let node = g.node(block);
        for k in 0..node.succs.len {
            if !self.below[row(g.succ(block, k))].must_trap {
                return false;
            }
        }
        node.succs.len > 0
    }

    /// Whether a way on calls and traps. Such ways are shared, so they count where they are taken.
    fn may_call_to_trap(&self, g: &Graph, block: Label) -> bool {
        for k in 0..g.node(block).succs.len {
            let next = self.below[row(g.succ(block, k))];
            if next.must_trap && next.must_call {
                return true;
            }
        }
        false
    }

    /// Adds what the block is to what lies below it, and that to its dominator's.
    fn gather(&mut self, g: &Graph, block: Label) {
        let node = g.node(block);
        let mut below = self.below[row(block)];
        below.must_call = node.calls || self.comes_to_call(g, block);
        below.must_trap = node.traps || self.comes_to_trap(g, block);
        below.calls |= node.calls || self.may_call_to_trap(g, block);
        below.loops |= node.is_head;
        self.below[row(block)] = below;
        let above = &mut self.below[row(node.idom)];
        above.calls |= below.calls;
        above.loops |= below.loops;
        above.blocks = above.blocks.saturating_add(below.blocks);
    }

    /// Whether the block, or the one to which it only jumps, steps and tests a counter at most.
    fn only_goes_on(&self, g: &Graph, block: Label) -> bool {
        let node = g.node(block);
        let jumps = node.succs.len == 1 && (node.work == 0 || node.gives_up);
        let at = if jumps { g.succ(block, 0) } else { block };
        let traps = |nth: u32| self.below[row(g.succ(at, nth))].must_trap;
        g.node(at).work <= 2 && g.node(at).succs.len == 2 && !traps(0) && !traps(1)
    }

    /// Whether the arm is taken for a tag of 1 or a word that is not 0, and the other way only goes
    /// on, as where a loop passes by the items that hold nothing. The turn may have been peeled.
    fn takes_item(&self, g: &Graph, arm: Label, other: Label) -> bool {
        let test = g.node(arm).idom;
        let is_turn = self.below[row(ENTRY)].loops;
        let way = g.node(test).if_one.or(g.node(test).if_nonzero);
        let is_way = matches!(way, Some(to) if to.id == arm.id);
        is_way && is_turn && self.only_goes_on(g, other) && !g.node(test).calls
    }

    /// How many times the frequency of a test is halved for this arm of it. Where neither arm is
    /// rare, the arm with far more blocks is taken to be the likelier, unless an arm calls: a long
    /// arm that calls is as often the exception. An error's arm, just after a call, stays unlikely.
    fn odds(&self, g: &Graph, arm: Label, other: Label) -> u32 {
        let a = self.below[row(arm)];
        let o = self.below[row(other)];
        if g.node(arm).depth != g.node(other).depth || o.must_trap {
            return 0;
        }
        if a.is_slow_way() && !o.must_call {
            let is_usual = finds_something(g, arm) || self.takes_item(g, arm, other);
            if is_usual { 1 } else { RARE }
        } else if o.is_slow_way() && !a.must_call {
            0
        } else if g.node(other).npreds != 1 {
            if a.calls || a.blocks < MAIN_PATH_BLOCKS {
                1
            } else {
                0
            }
        } else if a.calls || o.calls {
            let is_small = o.blocks / MAIN_PATH_BLOCKS >= a.blocks;
            if is_small && g.node(g.node(arm).idom).calls {
                SMALL
            } else {
                1
            }
        } else if a.blocks / MAIN_PATH_BLOCKS >= o.blocks {
            0
        } else if o.blocks / MAIN_PATH_BLOCKS >= a.blocks {
            SMALL
        } else {
            1
        }
    }

    fn halvings(&self, g: &Graph, block: Label) -> u32 {
        let node = g.node(block);
        let ways = g.node(node.idom).succs.len;
        if self.below[row(block)].must_trap && !self.below[row(node.idom)].must_trap {
            return MAX_HALVINGS;
        }
        if node.npreds != 1 || ways < 2 {
            return 0;
        }
        if ways > 2 {
            return SMALL.max(31 - u32::leading_zeros(ways));
        }
        let first = g.succ(node.idom, 0);
        let other = if first.id == block.id {
            g.succ(node.idom, 1)
        } else {
            first
        };
        self.odds(g, block, other)
    }

    fn door(&self, g: &Graph, block: Label) -> Door {
        let node = g.node(block);
        let above = g.node(node.idom);
        let below = self.below[row(block)];
        let is_arm = node.npreds == 1 && above.succs.len > 1;
        if node.is_head {
            Door::Edges
        } else if node.depth < above.depth
            || ((is_arm || node.npreds > 1) && (below.calls || below.loops))
        {
            Door::Start
        } else {
            Door::None
        }
    }

    /// A new region below this one.
    fn open(&mut self, parent: Region) -> Region {
        let region = Region { row: self.len };
        self.parents[region.at()] = parent;
        self.len = self.len.saturating_add(1);
        region
    }

    /// The block, or its nearest dominator, that lies in no more loops than this.
    fn no_deeper(&self, g: &Graph, block: Label, depth: u8) -> Label {
        let mut at = block;
        for counter in 0..u8::MAX {
            if g.node(at).depth <= depth {
                break;
            }
            at = self.place(at).outside;
        }
        at
    }

    /// The part of a test's share that goes to a join, where the other way leads to `other`.
    fn part_for_join(&self, g: &Graph, test: Label, join: Label, other: Label) -> u64 {
        let share = self.place(test).share;
        let node = g.node(other);
        if node.depth < g.node(test).depth || self.below[row(other)].must_trap {
            share
        } else if node.npreds != 1 {
            share / 2
        } else {
            let taken = share >> self.halvings(g, other).min(MAX_HALVINGS);
            let least = SMALL.max(self.odds(g, join, other)).min(MAX_HALVINGS);
            (share - taken).max(share >> least)
        }
    }

    /// Adds the block's share to what its edges lead to.
    fn hand_on(&mut self, g: &Graph, block: Label) {
        let node = g.node(block);
        let ways = node.succs.len;
        let share = self.place(block).share;
        for k in 0..ways {
            let to = g.succ(block, k);
            let depth = g.node(to).depth;
            let part = if depth < node.depth {
                self.place(self.no_deeper(g, block, depth)).share
            } else if ways < 2 {
                share
            } else if ways == 2 {
                self.part_for_join(g, block, to, g.succ(block, 1 - k))
            } else {
                share / ways as u64
            };
            self.brought[row(to)] = self.brought[row(to)].saturating_add(part);
        }
    }

    /// The head of the innermost loop that holds the block, or the entry.
    fn head_of(&self, g: &Graph, block: Label) -> Label {
        if g.node(block).is_head {
            block
        } else {
            self.nests[row(block)].head
        }
    }

    /// Finds the loop round the block, and tells the loops round it how deep it lies.
    fn nest(&mut self, g: &Graph, block: Label) {
        let node = g.node(block);
        let around = node.depth.saturating_sub(node.is_head as u8);
        let mut head = self.head_of(g, node.idom);
        for counter in 0..u8::MAX {
            if g.node(head).depth <= around {
                break;
            }
            head = self.nests[row(head)].head;
        }
        self.nests[row(block)] = Nest {
            head,
            deepest: node.depth,
        };
        for counter in 0..around {
            let nest = &mut self.nests[row(head)];
            if nest.deepest >= node.depth {
                break;
            }
            nest.deepest = node.depth;
            head = nest.head;
        }
    }

    /// Goes from the entry on, so that a block comes after its dominators.
    fn find_nests(&mut self, g: &Graph) {
        self.nests[0] = Nest {
            head: ENTRY,
            deepest: 0,
        };
        for k in (0..g.reached.saturating_sub(1)).rev() {
            self.nest(g, g.left(k));
        }
    }

    /// The depth that counts. Where loops lie deeper than frequencies reach, the outer ones give
    /// way to those inside them.
    fn level(&self, g: &Graph, block: Label) -> u8 {
        let depth = g.node(block).depth;
        let inside = self.nests[row(self.head_of(g, block))]
            .deepest
            .saturating_sub(depth);
        depth.min(order::LEVELS.saturating_sub(inside).max(1))
    }

    fn settle(&mut self, g: &Graph, block: Label, parts: bool) {
        let node = g.node(block);
        let above = *self.place(node.idom);
        let more = self.halvings(g, block);
        // What follows a loop runs as often as what leads to it.
        let level = self.place(self.no_deeper(g, node.idom, node.depth));
        let most = level.share.min(ENTRY_FREQUENCY);
        // A join runs as often as the ways into it are taken.
        let share = if node.npreds == 1 || more > 0 {
            most >> more.min(MAX_HALVINGS)
        } else {
            most.min(self.brought[row(block)])
        }
        .max(1);
        let door = if parts {
            self.door(g, block)
        } else {
            Door::None
        };
        let frequency = order::frequency(self.level(g, block)) * share;
        let region = match door {
            Door::None => above.region,
            Door::Start | Door::Edges => self.open(above.region),
        };
        let is_rare = is_rare(g, block, more, &above);
        self.places[row(block)] = Place {
            region,
            door,
            frequency,
            is_rare,
            share,
            outside: self.no_deeper(g, node.idom, node.depth.saturating_sub(1)),
            depth: depth_after(node.depth, is_rare),
        };
        self.hand_on(g, block);
    }

    /// The last block that the walk left is the entry, which stays in region 0. So do all others,
    /// unless the function `parts`.
    pub fn fill(&mut self, g: &Graph, parts: bool) {
        if g.reached == 0 || g.reached > BLOCKS {
            return;
        }
        for k in 0..g.reached - 1 {
            self.gather(g, g.left(k));
        }
        self.find_nests(g);
        self.places[0].frequency = order::frequency(g.node(ENTRY).depth) << MAX_HALVINGS;
        self.places[0].depth = depth_after(g.node(ENTRY).depth, false);
        self.hand_on(g, ENTRY);
        let mut k = g.reached - 1;
        while k > 0 {
            k -= 1;
            self.settle(g, g.left(k), parts);
        }
    }

    /// Puts counts from training in the place of the estimates, if each block has one. A count is
    /// the number of bits of how often the block ran. These only steer choices that are checked
    /// later, so a look-up that misses loses a hint, and stands in for no proof.
    pub fn take_counts(&mut self, g: &Graph, counts: &[u8], nblocks: usize) {
        let count = |block: Label| counts.get(block.id as usize).copied().unwrap_or(0) as u32;
        let entry = count(ENTRY);
        if counts.len() != nblocks || entry == 0 || g.reached == 0 || g.reached > BLOCKS {
            return;
        }
        for k in (0..g.reached - 1).rev() {
            let block = g.left(k);
            let (node, own) = (g.node(block), count(block));
            let is_level = !node.is_head && node.depth == g.node(node.idom).depth;
            let is_below_rare = is_level && self.place(node.idom).is_rare;
            let place = &mut self.places[row(block)];
            place.frequency = counted_frequency(own, entry);
            place.is_rare = own == 0 || own + RARE < count(node.idom) || is_below_rare;
            place.depth = counted_depth(own, entry);
        }
    }
}
