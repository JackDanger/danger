// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses the blocks that start with the image's address in a register, so that a way through the
//! function forms it once. It is a search, whose plan is checked. A block that ends without the
//! address sets it for those after it.

ghost { from Rattle.mid.specs.Edges use Edged, edge_at, edge_count };
ghost { from Rattle.mid.specs.Grown use Sized, block_row };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Pooling use Agrees, HandsOn, High, named };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify_theory.specs.Pooled use Serves };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use ids::Label;
use mid::{BLOCKS, Func, Reg, Term};
use mid_flow::graph::EDGES;
use mid_func::regs::{edge, edges};

/// Each sweep goes once more round the loops.
const SWEEPS: u32 = 3;

/// The start of block b is node 2b, and its end is the next.
const NODES: usize = 2 * BLOCKS;

/// What a block does with the address, and what the search finds of it.
#[derive(Clone, Copy)]
pub struct Use {
    /// It loads a number before its first call.
    pub early: bool,
    /// It loads one after its last call.
    pub late: bool,
    pub calls: bool,
    /// Some way on from its start loads one before a call, in the same loop or a deeper one.
    may: bool,
    /// Each way does, but for those that leave the loop or get stuck.
    must: bool,
    enters: bool,
    hands_on: bool,
}

pub const UNUSED: Use = Use {
    early: false,
    late: false,
    calls: false,
    may: false,
    must: false,
    enters: false,
    hands_on: false,
};

#[derive(Drop)]
pub struct Tables {
    pub uses: [Use; BLOCKS],
    /// The register that holds the address where each block starts, and where it ends.
    pub enters: [Option<Reg>; BLOCKS],
    pub leaves: [Option<Reg>; BLOCKS],
    /// Trees of the nodes that share a register, and the register of each root.
    parents: [u32; NODES],
    registers: [Option<Reg>; NODES],
}

fn ways(f: &Func, block: usize) -> u32
    requires { Sized f.now × Edged f.now × (block < f.now.nblocks) }
    ensures { result ≡ edge_count (block_row f.now block).term }
{
    edges(&f.blocks[block].term)
}

/// The block that the nth edge goes to.
fn way(f: &Func, block: usize, nth: u32) -> usize
    requires {
        Sized f.now
        × Edged f.now
        × (block < f.now.nblocks)
        × (nth < edge_count (block_row f.now block).term)
    }
    ensures { result ≡ edge_at f.now (block_row f.now block).term nth }
{
    edge(f, &f.blocks[block].term, nth).id as usize
}

/// A block past the list's end has none.
pub fn at(registers: &[Option<Reg>], block: usize) -> Option<Reg>
    ensures { result ≡ named registers.now block }
{
    if block < registers.len() {
        registers[block]
    } else {
        None
    }
}

pub fn serves(held: Option<Reg>, wanted: Option<Reg>) -> bool
    ensures { T result → Serves held wanted }
{
    let Some(wanted) = wanted else {
        return true;
    };
    match held {
        Some(held) => held.id == wanted.id,
        None => false,
    }
}

fn is_new(f: &Func, register: Option<Reg>) -> bool
    ensures { T result → High f.now register }
{
    match register {
        Some(reg) => f.nregs <= reg.id as usize,
        None => true,
    }
}

fn hands_on(f: &Func, enters: &[Option<Reg>], leaves: &[Option<Reg>], block: usize) -> bool
    requires { Sized f.now × Edged f.now × (block < f.now.nblocks) }
    ensures { T result → HandsOn f.now enters.now leaves.now block }
{
    let last = at(leaves, block);
    for k in 0..ways(f, block) {
        if !serves(last, at(enters, way(f, block, k))) {
            return false;
        }
    }
    is_new(f, last)
}

/// Whether each block ends with what those after it start with.
pub fn agrees(f: &Func, enters: &[Option<Reg>], leaves: &[Option<Reg>]) -> bool
    requires { Sized f.now × Edged f.now }
    ensures { T result → Agrees f.now enters.now leaves.now }
{
    for block in 0..f.nblocks {
        if !hands_on(f, enters, leaves, block) {
            return false;
        }
    }
    serves(None, at(enters, 0))
}

fn row(block: Label) -> usize
    ensures { result < BLOCKS }
{
    block.id as usize % BLOCKS
}

/// The source of the nth edge into the block.
fn source(a: &Analyses, block: usize, nth: u32) -> usize
    ensures { result < BLOCKS }
{
    let first = a.graph.preds[block % BLOCKS].first;
    row(a.graph.sources[first.saturating_add(nth) as usize % EDGES])
}

impl Tables {
    fn look_ahead(&mut self, f: &Func, a: &Analyses, block: usize)
        requires { Sized f.now × Edged f.now × (block < f.now.nblocks) }
    {
        let (mut may, mut must) = (false, true);
        for k in 0..ways(f, block) {
            let to = way(f, block, k) % BLOCKS;
            let is_stuck = matches!(f.blocks[to].term, Term::Stuck);
            if a.loops.depth[to] >= a.loops.depth[block] && !is_stuck {
                may |= self.uses[to].may;
                must &= self.uses[to].must;
            }
        }
        let own = &mut self.uses[block];
        own.may = own.early || (may && !own.calls);
        own.must = own.early || (may && must && !own.calls);
    }

    /// Whether one way in brings the address, and each other does too or loses nothing by setting
    /// it.
    fn is_brought(&self, f: &Func, a: &Analyses, block: Label) -> bool {
        let must = self.uses[row(block)].must;
        let mut brings = false;
        for k in 0..a.graph.preds[row(block)].len {
            let from = source(a, row(block), k);
            let before = self.uses[from];
            if before.late || (before.enters && !before.calls) {
                brings = true;
            } else if !must || !matches!(f.blocks[from].term, Term::Jump { .. }) {
                return false;
            }
        }
        brings
    }

    fn root(&mut self, node: usize) -> usize
        ensures { result < 2 * BLOCKS }
    {
        let mut at = node % NODES;
        for step in 0..NODES {
            let parent = self.parents[at] as usize % NODES;
            if parent == at {
                break;
            }
            self.parents[at] = self.parents[parent];
            at = parent;
        }
        at
    }

    fn unite(&mut self, one: usize, other: usize) {
        let (one, other) = (self.root(one), self.root(other));
        self.parents[one.max(other)] = one.min(other) as u32;
    }

    /// Puts the block's start with the ends that lead to it, and with its own if it keeps the
    /// address.
    fn join(&mut self, a: &Analyses, block: Label) {
        let start = 2 * row(block);
        if !self.uses[row(block)].calls {
            self.unite(start, start + 1);
        }
        for k in 0..a.graph.preds[row(block)].len {
            let from = source(a, row(block), k);
            self.unite(start, 2 * from + 1);
            self.uses[from].hands_on = true;
        }
    }

    /// The register of the node's tree, if it is wanted. The first to ask gets the next one.
    fn register(&mut self, is_wanted: bool, node: usize, next: &mut u32) -> Option<Reg> {
        if !is_wanted {
            return None;
        }
        let root = self.root(node);
        if self.registers[root].is_none() {
            self.registers[root] = Some(Reg { id: *next });
            *next = next.saturating_add(1);
        }
        self.registers[root]
    }

    /// Returns how many registers it names, after the function's own.
    fn name(&mut self, f: &Func, a: &Analyses) -> u32
        requires { Sized f.now }
    {
        for node in 0..2 * f.nblocks {
            self.parents[node] = node as u32;
            self.registers[node] = None;
        }
        for b in 0..f.nblocks {
            if self.uses[b].enters {
                self.join(a, Label { id: b as u32 });
            }
        }
        let mut next = f.nregs as u32;
        for b in 0..f.nblocks {
            self.enters[b] = self.register(self.uses[b].enters, 2 * b, &mut next);
            self.leaves[b] = self.register(self.uses[b].hands_on, 2 * b + 1, &mut next);
        }
        next.saturating_sub(f.nregs as u32)
    }

    /// Goes from `uses` to `enters` and `leaves`, and returns how many registers they name. A loop
    /// keeps the address only if each turn needs it.
    pub fn search(&mut self, f: &Func, a: &Analyses) -> u32
        requires { Sized f.now × Edged f.now × Analyzed a.now f.now }
    {
        let reached = a.graph.norder;
        for sweep in 0..SWEEPS {
            for i in 0..reached {
                self.look_ahead(f, a, a.graph.order[reached - 1 - i].id as usize);
            }
        }
        for i in 1..reached {
            let b = row(a.graph.order[i]);
            let own = &mut self.uses[b];
            own.enters = own.must || (own.may && !a.loops.is_head[b]);
        }
        for sweep in 0..SWEEPS {
            for i in 1..reached {
                let block = a.graph.order[i];
                let stays = self.uses[row(block)].enters && self.is_brought(f, a, block);
                self.uses[row(block)].enters = stays;
            }
        }
        self.name(f, a)
    }
}
