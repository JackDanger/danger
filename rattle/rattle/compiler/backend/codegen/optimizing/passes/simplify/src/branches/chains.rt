// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Spares edges in a long chain of tests. An edge that is threaded past a test goes round the block
//! that joined the ways, so what it joined is joined again at each later link of the chain.

ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::walk::threading::Copies;
use ids::Label;
use mid::{BLOCKS, Func, INSTS, Inst};

/// How many phis the chains may add in a round before they are cut short.
const MAX_PHIS: u64 = 4096;

/// How many values a chain may then carry.
const MAX_CARRIED: u64 = 8;

/// How many rows are looked at.
const MAX_ROWS: u32 = 64;

/// How many values the block joins.
fn joined(f: &Func, block: Label) -> u64
    requires { Good f.now }
{
    let rows = f.blocks[block.id as usize % BLOCKS].insts;
    let mut count = 0u64;
    for k in 0..rows.len.min(MAX_ROWS) {
        let row = rows.first.wrapping_add(k) as usize % INSTS;
        if !matches!(f.insts[row], Inst::Move { .. }) {
            return count;
        }
        count = count.saturating_add(1);
    }
    count
}

/// The chain so far: its last block, the values that it carries, and the phis of all chains.
#[derive(Clone, Copy)]
struct Chain {
    last: u32,
    carried: u64,
    phis: u64,
}

impl Chain {
    /// Returns whether an edge to the block may be threaded.
    fn takes(&mut self, f: &Func, a: &Analyses, to: Label) -> bool
        requires { Good f.now × Analyzed a.now f.now }
    {
        if to.id == self.last {
            return true;
        }
        if a.dom.idom[to.id as usize % BLOCKS].id != self.last {
            self.carried = 0;
        }
        self.phis = self.phis.saturating_add(self.carried);
        if self.phis > MAX_PHIS && self.carried > MAX_CARRIED {
            self.last = u32::MAX;
            return false;
        }
        self.carried = self.carried.saturating_add(joined(f, to));
        self.last = to.id;
        true
    }
}

pub fn spare(f: &Func, a: &Analyses, copies: &mut Copies)
    requires { Good f.now × Analyzed a.now f.now }
    ensures { OnlyListed copies.old copies.new }
{
    let mut chain = Chain {
        last: u32::MAX,
        carried: 0,
        phis: 0,
    };
    for k in 0..copies.take_all() {
        let edge = copies.list[k];
        if chain.takes(f, a, edge.to) {
            copies.keep(edge);
        }
    }
}
