// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The linear order of a function's instructions. Each instruction and each terminator has an
//! index i and two program points: it reads at 2i and writes at 2i + 1.

ghost { from Rattle.register_alloc.specs.Input use Numbered, Shaped, indices };

use low_func::{regs, rows};
use wide_low::{BLOCKS, Func};

pub const INDICES: usize = wide_low::INSTS + BLOCKS;

pub const POINTS: usize = 2 * INDICES;

pub const EDGES: usize = 2 * BLOCKS + wide_low::CASES;

/// The next row of a linked list that is kept in a table.
#[derive(Clone, Copy)]
pub enum Link {
    End,
    To { row: u32 },
}

#[derive(Clone, Copy)]
pub struct Edge {
    pub from: u32,
    pub next: Link,
}

#[derive(Drop)]
pub struct Order {
    /// The first index of each block, and after the last block the number of indices.
    pub starts: [u32; BLOCKS + 1],
    /// The edges into each block.
    pub preds: [Link; BLOCKS],
    pub edges: [Edge; EDGES],
    /// The instruction is a move, a constant or a havoc whose result nothing reads.
    pub dead: [bool; INDICES],
}

/// The loop depth up to which frequencies differ.
pub const LEVELS: u8 = 6;

/// An estimate of how often a block at this loop depth runs: eight times for each level.
pub fn frequency(depth: u8) -> u64
    ensures { result ≤ 2 ^ 18 }
{
    if depth < LEVELS {
        1 << (3 * depth)
    } else {
        1 << 18
    }
}

/// Numbers the instructions, none of them dead, and returns the number of program points.
pub fn fill<O, C>(f: &Func<O, C>, order: &mut Order) -> u32
    requires { Shaped f.now }
    ensures { Numbered f.now order.new × (result ≡ 2 * indices f.now f.now.nblocks) }
{
    order.starts[0] = 0;
    for b in 0..f.nblocks {
        order.starts[b + 1] = order.starts[b] + rows::block(f, b).insts.len + 1;
        order.preds[b] = Link::End;
    }
    for row in 0..order.starts[f.nblocks] {
        order.dead[row as usize] = false;
    }
    let mut row = 0;
    for from in 0..f.nblocks as u32 {
        let term = &rows::block(f, from as usize).term;
        for k in 0..regs::edges(term) {
            let to = regs::edge(f, term, k).id as usize;
            let next = order.preds[to];
            order.edges[row as usize] = Edge { from, next };
            order.preds[to] = Link::To { row };
            row += 1;
        }
    }
    2 * order.starts[f.nblocks]
}
