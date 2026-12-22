// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blocks of a function as the search for splits reads them, with their dominators. A row that
//! is read from a table is taken modulo the table's size, so that the tables need no invariant.

ghost { from Rattle.register_alloc.specs.Input use Numbered, Shaped };
ghost { from Rattle.register_alloc.specs.TheConstants use order-POINTS as POINTS };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS, INSTS };

use crate::order::{EDGES, Link, Order, POINTS};
use ids::{ENTRY, Label, Run, Signatures};
use low_func::target::{FuncOf, Machine};
use low_func::{regs, rows};
use wide_low::{BLOCKS, Func, Inst, Term};

/// The row of a block.
pub fn row(block: Label) -> usize
    ensures { result < BLOCKS }
{
    block.id as usize % BLOCKS
}

/// A point that was read from a table, cut at the last one.
pub fn point(p: u32) -> u32
    ensures { result ≤ POINTS }
{
    if p < POINTS as u32 { p } else { POINTS as u32 }
}

#[derive(Clone, Copy)]
pub struct Node {
    /// The block's program points are `start .. end`.
    pub start: u32,
    pub end: u32,
    pub depth: u8,
    /// A run of the table of successors.
    pub succs: Run,
    pub npreds: u32,
    pub calls: bool,
    pub traps: bool,
    /// The block sets a constant and does nothing else, as where a guard fails.
    pub gives_up: bool,
    /// The place in reverse postorder, where the entry leads to the block.
    pub rank: Option<u32>,
    pub idom: Label,
    /// The last block whose dominator was looked for from here.
    climbed_for: Option<u32>,
    /// An edge that goes back leads to the block.
    pub is_head: bool,
    /// Where the block goes if the word that it compares with 0 is another.
    pub if_nonzero: Option<Label>,
    /// Where it goes if what it compares in memory with 1 is 1.
    pub if_one: Option<Label>,
    /// How many of its lines do more than move.
    pub work: u32,
}

/// A block with more ways in marks the rows that it climbs.
const MANY: u32 = 16;

const BLANK: Node = Node {
    start: 0,
    end: 0,
    depth: 0,
    succs: Run { first: 0, len: 0 },
    npreds: 0,
    calls: false,
    traps: false,
    gives_up: false,
    rank: None,
    idom: ENTRY,
    climbed_for: None,
    is_head: false,
    if_nonzero: None,
    if_one: None,
    work: 0,
};

/// A block whose first `done` edges have been followed.
#[derive(Clone, Copy)]
pub struct Visit {
    pub block: Label,
    pub done: u32,
}

#[derive(Drop)]
pub struct Graph {
    pub nodes: [Node; BLOCKS],
    pub len: usize,
    pub succs: [Label; EDGES],
    /// The blocks that the entry reaches, in the order in which the walk leaves them.
    pub post: [Label; BLOCKS],
    pub reached: usize,
    pub stack: [Visit; BLOCKS],
}

fn has_call<O, C>(f: &Func<O, C>, sigs: &Signatures, insts: Run) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    for k in insts.first..insts.first + insts.len {
        if regs::clobbers(sigs, rows::inst(f, k as usize)) {
            return true;
        }
    }
    false
}

fn only_sets<M: Machine>(f: &FuncOf<M>, insts: Run) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    let mut sets = false;
    for k in insts.first..insts.first + insts.len {
        match *rows::inst(f, k as usize) {
            Inst::Op { op } => {
                if M::constant(op).is_none() {
                    return false;
                }
                sets = true;
            }
            Inst::Call { .. } | Inst::Address { .. } => return false,
            Inst::Nop | Inst::Move { .. } | Inst::Havoc { .. } => {}
        }
    }
    sets
}

fn last_op<M: Machine>(f: &FuncOf<M>, insts: Run) -> Option<M::Op>
    requires { insts.first + insts.len ≤ INSTS }
{
    if insts.len == 0 {
        return None;
    }
    match *rows::inst(f, (insts.first + insts.len - 1) as usize) {
        Inst::Op { op } => Some(op),
        _ => None,
    }
}

fn way_if_nonzero<M: Machine>(f: &FuncOf<M>, insts: Run, term: &Term<M::Cond>) -> Option<Label>
    requires { insts.first + insts.len ≤ INSTS }
{
    let Term::Jcc { cond, yes, no } = *term else {
        return None;
    };
    match M::asks_nonzero(last_op::<M>(f, insts), cond) {
        Some(true) => Some(yes),
        Some(false) => Some(no),
        None => None,
    }
}

fn way_if_one<M: Machine>(f: &FuncOf<M>, insts: Run, term: &Term<M::Cond>) -> Option<Label>
    requires { insts.first + insts.len ≤ INSTS }
{
    let Term::Jcc { cond, yes, no } = *term else {
        return None;
    };
    let is_taken = M::asks_one(last_op::<M>(f, insts), cond)?;
    Some(if is_taken { yes } else { no })
}

fn work_in<M: Machine>(f: &FuncOf<M>, insts: Run) -> u32
    requires { insts.first + insts.len ≤ INSTS }
{
    let mut work = 0u32;
    for k in insts.first..insts.first + insts.len {
        if !matches!(*rows::inst(f, k as usize), Inst::Nop | Inst::Move { .. }) {
            work = work.saturating_add(1);
        }
    }
    work
}

impl Graph {
    pub fn node(&self, block: Label) -> &Node {
        &self.nodes[row(block)]
    }

    /// The nth successor of the block.
    pub fn succ(&self, block: Label, nth: u32) -> Label {
        let first = self.node(block).succs.first as usize;
        self.succs[(first + nth as usize) % EDGES]
    }

    /// The nth block that the walk left.
    pub fn left(&self, nth: usize) -> Label {
        self.post[nth % BLOCKS]
    }

    fn read<M: Machine>(&mut self, f: &FuncOf<M>, sigs: &Signatures, order: &Order)
        requires { Shaped f.now × Numbered f.now order.now }
    {
        let mut first = 0;
        for b in 0..f.nblocks {
            let block = rows::block(f, b);
            let len = regs::edges(&block.term);
            for k in 0..len {
                self.succs[(first + k) as usize] = regs::edge(f, &block.term, k);
            }
            let mut node = BLANK;
            node.start = 2 * order.starts[b];
            node.end = 2 * order.starts[b + 1];
            node.depth = block.depth;
            node.succs = Run { first, len };
            node.calls = has_call(f, sigs, block.insts);
            node.traps = matches!(block.term, Term::Trap);
            node.gives_up = len < 2 && only_sets::<M>(f, block.insts);
            node.if_nonzero = way_if_nonzero::<M>(f, block.insts, &block.term);
            node.if_one = way_if_one::<M>(f, block.insts, &block.term);
            node.work = work_in::<M>(f, block.insts);
            self.nodes[b] = node;
            first += len;
        }
        self.len = f.nblocks;
    }

    /// Counts the edge, and answers whether the walk meets its block for the first time.
    fn arrive(&mut self, block: Label) -> bool {
        let node = &mut self.nodes[row(block)];
        node.npreds = node.npreds.saturating_add(1);
        if node.rank.is_some() {
            return false;
        }
        node.rank = Some(0);
        true
    }

    /// Each turn follows an edge or leaves a block.
    fn walk(&mut self) {
        let mut top = 1;
        self.stack[0] = Visit {
            block: ENTRY,
            done: 0,
        };
        self.nodes[0].rank = Some(0);
        let mut reached = 0;
        let mut turns = EDGES + BLOCKS;
        while top > 0 && turns > 0 && reached < BLOCKS {
            turns -= 1;
            let Visit { block, done } = self.stack[top - 1];
            if done < self.node(block).succs.len {
                self.stack[top - 1].done = done + 1;
                let to = self.succ(block, done);
                if self.arrive(to) && top < BLOCKS {
                    self.stack[top] = Visit { block: to, done: 0 };
                    top += 1;
                }
            } else {
                self.post[reached] = block;
                reached += 1;
                top -= 1;
            }
        }
        for k in 0..reached {
            self.nodes[row(self.post[k])].rank = Some((reached - 1 - k) as u32);
        }
        self.reached = reached;
    }

    fn is_later(&self, a: Label, b: Label) -> bool {
        self.node(a).rank.unwrap_or(0) > self.node(b).rank.unwrap_or(0)
    }

    /// The nearest block that dominates both.
    fn common(&self, x: Label, y: Label) -> Label {
        let mut a = x;
        let mut b = y;
        let mut turns = 2 * BLOCKS;
        while a.id != b.id && turns > 0 {
            turns -= 1;
            if self.is_later(a, b) {
                a = self.node(a).idom;
            } else {
                b = self.node(b).idom;
            }
        }
        a
    }

    /// Whether the way up from `from` meets one that was climbed for the block before. It then lies
    /// below `meet`, so that a block with many ways in climbs each row once.
    fn climbs_to_mark(&mut self, meet: Label, from: Label, block: Label) -> bool {
        let mut at = from;
        for turn in 0..BLOCKS {
            if !self.is_later(at, meet) {
                return false;
            }
            if self.node(at).climbed_for == Some(block.id) {
                return true;
            }
            self.nodes[row(at)].climbed_for = Some(block.id);
            at = self.node(at).idom;
        }
        false
    }

    /// Only the edges that go forward count, which is exact where the graph is reducible.
    fn dominate(&mut self, order: &Order, block: Label) {
        let mut idom = None;
        let has_many = self.node(block).npreds > MANY;
        let mut at = order.preds[row(block)];
        let mut left = EDGES;
        while let Link::To { row: edge_row } = at {
            if left == 0 {
                break;
            }
            left -= 1;
            let edge = order.edges[edge_row as usize % EDGES];
            at = edge.next;
            let from = Label { id: edge.from };
            if self.node(from).rank.is_none() {
                continue;
            }
            if !self.is_later(block, from) {
                self.nodes[row(block)].is_head = true;
            } else if let Some(other) = idom {
                if !has_many || !self.climbs_to_mark(other, from, block) {
                    idom = Some(self.common(other, from));
                }
            } else {
                idom = Some(from);
            }
        }
        self.nodes[row(block)].idom = idom.unwrap_or(ENTRY);
    }

    pub fn fill<M: Machine>(&mut self, f: &FuncOf<M>, sigs: &Signatures, order: &Order)
        requires { Shaped f.now × Numbered f.now order.now }
    {
        self.read::<M>(f, sigs, order);
        self.walk();
        let mut k = self.reached;
        while k > 0 {
            k -= 1;
            self.dominate(order, self.left(k));
        }
    }
}
