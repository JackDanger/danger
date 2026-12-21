// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that the pass has to drop, loops that have to stay, and claims that the check has to refuse.

mod dropped;
mod forged;
mod kept;
mod random;

use loops::idle::Tables;
use mid::{Func, Reg, Term};
use mid_flow::dom::Dom;
use mid_flow::graph::Graph;
use mid_flow::loops::Loops;
use mid_func::shape;
use write::Block;

#[derive(Drop)]
pub struct Pass {
    pub function: &'static mut Func,
    graph: &'static mut Graph,
    dom: &'static mut Dom,
    loops: &'static mut Loops,
    tables: &'static mut Tables,
}

impl Pass {
    /// Whether the search finds a loop. The check has to take whatever it finds.
    fn run(&mut self, blocks: &[Block], returned: Reg) -> bool {
        write::write(self.function, blocks, returned);
        assert!(shape::fits(self.function));
        self.graph.fill(self.function);
        self.dom.fill(self.graph);
        self.loops.fill(self.graph, self.dom);
        if !self.tables.search(self.function, self.graph, self.loops) {
            return false;
        }
        assert!(self.tables.holds(self.function));
        self.tables.drop_loops(self.function);
        true
    }

    /// Each of the blocks becomes a jump to the return.
    pub fn drops(&mut self, claim: &str, blocks: &[Block]) {
        let exit = blocks.len() as u32 + 1;
        let mut holds = self.run(blocks, write::FLAG);
        for index in 1..blocks.len() + 1 {
            holds &= self.jumps(index, exit);
        }
        expect(claim, holds && self.jumps(0, 1));
    }

    pub fn jumps(&self, index: usize, target: u32) -> bool {
        let block = &self.function.blocks[index];
        match block.term {
            Term::Jump { to } => block.insts.len == 0 && to.id == target,
            _ => false,
        }
    }

    pub fn keeps(&mut self, claim: &str, blocks: &[Block], returned: Reg) {
        expect(claim, !self.run(blocks, returned));
    }
}

fn main() {
    let mut pass = Pass {
        function: zeroed(),
        graph: zeroed(),
        dom: zeroed(),
        loops: zeroed(),
        tables: zeroed(),
    };
    dropped::run(&mut pass);
    kept::run(&mut pass);
    random::run(&mut pass);
    forged::run(pass.function);
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}

pub fn expect(claim: &str, holds: bool) {
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, claim);
    assert!(holds);
}
