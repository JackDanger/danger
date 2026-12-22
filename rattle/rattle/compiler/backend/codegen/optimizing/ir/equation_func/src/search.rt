// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order in which to look for the least equations at each block's start: a block is walked
//! again while a block that follows it has gained one. What is found is checked
//! afterwards, so a fault here can only refuse.

ghost {
  from Rattle.equation_func.specs.Searching use Building, Gives, Graph, Listing, Searching, label_at
};
ghost { from Rattle.equation_func.specs.TheConstants use equations-MEMBERS as MEMBERS };
ghost { from Rattle.equation_func.types use equations-Entries as Entries };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };
ghost { from native.List use get_or };

use crate::backward::Backward;
use crate::equations::{Entries, Set};
use crate::sharing::{LONG, NO_WAY, Sharing};
use ids::{Label, Run};
use wide_low::{BLOCKS, CASES};

pub(crate) const EDGES: usize = 2 * BLOCKS + CASES;

/// The most blocks a search walks, so that it ends whatever the walks find.
const MAX_WALKS: u64 = 1 << 40;

/// The rounds in postorder, which are enough for most functions.
const PLAIN_ROUNDS: u32 = 2;

/// A block on the way down the graph, and how many of its edges are followed.
#[derive(Clone, Copy)]
pub struct Visit {
    pub block: Label,
    pub taken: u32,
}

/// Where a block's equations were put. They may have been put again since.
#[derive(Clone, Copy)]
pub struct Kept {
    pub block: Label,
    pub first: u32,
}

/// A block is listed again each time that its equations grow, until the list is compacted.
const KEPT: usize = 4 * BLOCKS;

/// No edge to the block has been met.
const UNMET: u32 = NO_WAY - 1;

#[derive(Drop)]
pub struct Search {
    /// The edges of each block so far, as runs of `targets`.
    pub edges: [Run; BLOCKS],
    pub nblocks: usize,
    pub targets: [Label; EDGES],
    pub ntargets: usize,
    pub full: bool,
    pub order: [Label; BLOCKS],
    pub norder: usize,
    pub path: [Visit; BLOCKS],
    pub seen: [bool; BLOCKS],
    /// When each block last was walked and last gained an equation, by `clock`.
    pub walked: [u64; BLOCKS],
    pub grown: [u64; BLOCKS],
    pub clock: u64,
    /// The place in `order`, and whether no block has gained an equation in this round.
    pub at: usize,
    pub settled: bool,
    /// In the order of their rows.
    pub kept: [Kept; KEPT],
    pub nkept: usize,
    /// The table had no room, so the search began again with lists that blocks share.
    pub shares: bool,
    pub sharing: Sharing,
    /// For each block, the only block that leads to it, or `NO_WAY`.
    pub ways: [u32; BLOCKS],
    /// The rounds that have ended.
    pub rounds: u32,
    pub backward: Backward,
}

impl Search {
    pub fn clear(&mut self)
        ensures { Building self.new 0 }
    {
        self.nblocks = 0;
        self.ntargets = 0;
        self.full = false;
    }

    /// Adds the next block of the graph, of at most `BLOCKS`.
    pub fn add_block(&mut self)
        requires { Building self.old self.old.nblocks × (self.old.nblocks < BLOCKS) }
        ensures { Building self.new (self.old.nblocks + 1) }
    {
        self.edges[self.nblocks] = Run {
            first: self.ntargets as u32,
            len: 0,
        };
        self.seen[self.nblocks] = false;
        self.walked[self.nblocks] = 0;
        self.grown[self.nblocks] = 1;
        self.nblocks += 1;
    }

    /// Adds an edge from the last block.
    pub fn add_edge(&mut self, to: Label)
        requires { Building self.old self.old.nblocks × (0 < self.old.nblocks) }
        ensures { Building self.new self.old.nblocks }
    {
        if self.ntargets == EDGES {
            self.full = true;
            return;
        }
        self.targets[self.ntargets] = to;
        self.ntargets += 1;
        self.edges[self.nblocks - 1].len += 1;
    }

    /// Lists in postorder what is reached from `root` and not seen yet.
    fn descend(&mut self, root: Label)
        requires {
            Listing self.old self.old.nblocks 0
            × (root.id < self.old.nblocks)
            × (get_or self.old.seen root.id false ≡ false)
        }
        ensures { Listing self.new self.old.nblocks 0 }
    {
        self.seen[root.id as usize] = true;
        self.path[0] = Visit {
            block: root,
            taken: 0,
        };
        let mut depth = 1;
        while depth > 0 {
            let visit = self.path[depth - 1];
            let block = visit.block;
            let edges = self.edges[block.id as usize];
            if visit.taken == edges.len {
                self.order[self.norder] = block;
                self.norder += 1;
                depth -= 1;
                continue;
            }
            self.path[depth - 1].taken += 1;
            let next = self.targets[(edges.first + visit.taken) as usize];
            if !self.seen[next.id as usize] {
                self.seen[next.id as usize] = true;
                self.path[depth] = Visit {
                    block: next,
                    taken: 0,
                };
                depth += 1;
            }
        }
    }

    /// Starts the search of the graph, and returns whether the graph is whole.
    pub fn begin(&mut self, entries: &mut Entries) -> bool
        requires { Building self.old self.old.nblocks × (0 < self.old.nblocks) }
        ensures { result ≡ true → Searching self.new entries.new self.old.nblocks }
    {
        let mut whole = !self.full;
        for k in 0..self.ntargets {
            whole &= (self.targets[k].id as usize) < self.nblocks;
        }
        if !whole {
            return false;
        }
        self.norder = 0;
        for b in 0..self.nblocks {
            if !self.seen[b] {
                self.descend(Label { id: b as u32 });
            }
        }
        entries.clear(self.nblocks);
        self.shares = false;
        self.sharing.clear();
        self.nkept = 0;
        self.clock = 1;
        self.rounds = 0;
        self.at = 0;
        self.settled = true;
        true
    }

    /// `grown` and `walked` share a clock, and a gain in a block's own walk has that walk's time.
    /// So that gain calls for another walk only where the block is its own successor.
    fn is_stale(&self, block: Label) -> bool
        requires { Graph self.now self.now.nblocks × (block.id < self.now.nblocks) }
    {
        let walked = self.walked[block.id as usize];
        let edges = self.edges[block.id as usize];
        let mut stale = self.grown[block.id as usize] > walked;
        for k in 0..edges.len {
            let target = self.targets[(edges.first + k) as usize];
            stale |= self.grown[target.id as usize] >= walked;
        }
        stale
    }

    /// From the third round on, the two orders take turns.
    fn end_round(&mut self)
        requires {
            (self.old.norder ≤ BLOCKS)
            × ((i : ℕ) → i < self.old.norder → label_at self.old.order i < self.old.nblocks)
        }
        ensures {
            ((i : ℕ) → i < self.new.norder → label_at self.new.order i < self.new.nblocks)
            × (self.new ≡ record self.old {
                  order = self.new.order;
                  rounds = self.new.rounds;
                  backward = self.new.backward;
                })
        }
    {
        self.rounds = self.rounds.saturating_add(1);
        if self.rounds < PLAIN_ROUNDS {
            return;
        }
        if self.rounds == PLAIN_ROUNDS {
            self.backward
                .find(&self.edges, &self.targets, &self.order, self.norder);
        }
        for k in 0..self.norder {
            let other = self.backward.order[k];
            if (other.id as usize) < self.nblocks {
                self.backward.order[k] = self.order[k];
                self.order[k] = other;
            }
        }
    }

    pub fn next_block(&mut self) -> Next
        requires { (t : Entries) × Searching self.old t self.old.nblocks }
        ensures {
            Gives self.old self.new self.old.nblocks result
            × ((t : Entries)
                → Searching self.old t self.old.nblocks
                → Searching self.new t self.old.nblocks)
        }
    {
        if self.clock >= MAX_WALKS {
            return Next::Done;
        }
        loop {
            if self.at == self.norder {
                if self.settled {
                    return Next::Done;
                }
                self.at = 0;
                self.settled = true;
                self.end_round();
            }
            let block = self.order[self.at];
            self.at += 1;
            if self.is_stale(block) {
                self.clock += 1;
                self.walked[block.id as usize] = self.clock;
                return Next::Walk { block };
            }
        }
    }

    /// Takes back the rows of equations that were put again.
    fn compact(&mut self, entries: &mut Entries)
        requires { Searching self.old entries.old self.old.nblocks }
        ensures {
            Searching self.new entries.new self.old.nblocks × (self.new.clock ≡ self.old.clock)
        }
    {
        let mut rows = 0;
        let mut nkept = 0;
        for k in 0..self.nkept {
            let kept = self.kept[k];
            let block = kept.block;
            let run = entries.of[block.id as usize];
            if run.first == kept.first && run.len > 0 && rows <= run.first {
                entries.move_down(block, rows);
                self.kept[nkept] = Kept { block, first: rows };
                nkept += 1;
                rows += run.len;
            }
        }
        entries.len = rows as usize;
        self.nkept = nkept;
    }

    fn find_ways(&mut self)
        requires { Graph self.old self.old.nblocks }
        ensures { self.new ≡ record self.old { ways = self.new.ways } }
    {
        for b in 0..self.nblocks {
            self.ways[b] = UNMET;
        }
        for b in 0..self.nblocks {
            let edges = self.edges[b];
            for k in 0..edges.len {
                let to = self.targets[(edges.first + k) as usize].id as usize;
                let way = self.ways[to];
                self.ways[to] = if way == UNMET || way == b as u32 {
                    b as u32
                } else {
                    NO_WAY
                };
            }
        }
    }

    /// Every block is walked again.
    fn begin_to_share(&mut self, entries: &mut Entries)
        requires { Searching self.old entries.old self.old.nblocks }
        ensures {
            Searching self.new entries.new self.old.nblocks × (self.new.clock ≡ self.old.clock)
        }
    {
        entries.clear(self.nblocks);
        for b in 0..self.nblocks {
            self.walked[b] = 0;
            self.grown[b] = 1;
        }
        self.find_ways();
        self.shares = true;
        self.nkept = 0;
        self.at = 0;
    }

    fn share(&mut self, entries: &mut Entries, block: Label, needs: &Set) -> bool
        requires {
            Searching self.old entries.old self.old.nblocks
            × (block.id < self.old.nblocks)
            × (needs.now.len ≤ MEMBERS)
        }
        ensures {
            Searching self.new entries.new self.old.nblocks × (self.new.clock ≡ self.old.clock)
        }
    {
        if needs.len < LONG || block.id == 0 {
            entries.store(block, needs)
        } else {
            self.sharing
                .store(entries, block, self.ways[block.id as usize], needs)
        }
    }

    /// Keeps what a walk of the block needed, and returns whether there was room.
    pub fn keep(&mut self, entries: &mut Entries, block: Label, needs: &Set) -> bool
        requires {
            Searching self.old entries.old self.old.nblocks
            × (block.id < self.old.nblocks)
            × (0 < self.old.norder)
            × (needs.now.len ≤ MEMBERS)
        }
        ensures {
            Searching self.new entries.new self.old.nblocks × (self.new.clock ≡ self.old.clock)
        }
    {
        // A walk only adds to what was loaded, so an equal length means nothing new.
        let also = entries.also[block.id as usize].len as usize;
        if needs.len == entries.of[block.id as usize].len as usize + also {
            return true;
        }
        self.grown[block.id as usize] = self.clock;
        self.settled = false;
        if self.shares {
            return self.share(entries, block, needs);
        }
        if self.nkept == KEPT || !entries.has_room(needs) {
            entries.of[block.id as usize].len = 0;
            self.compact(entries);
            if self.nkept == KEPT || !entries.has_room(needs) {
                self.begin_to_share(entries);
                return true;
            }
        }
        self.kept[self.nkept] = Kept {
            block,
            first: entries.len as u32,
        };
        self.nkept += 1;
        entries.store(block, needs)
    }
}

#[derive(Drop)]
pub enum Next {
    Walk { block: Label },
    Done,
}
