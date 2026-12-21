// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A chain of blocks whose equations have no room unless the blocks share them.

use equation::Equation;
use equation_func::Tables;
use equation_func::search::Next;
use ids::Label;
use machine::Reg;
use wide_low::Loc;

const BLOCKS: u32 = 9000;

fn value(n: u32) -> Equation {
    let place = Loc::Gpr { reg: Reg { n } };
    Equation::Same {
        before: place,
        after: place,
    }
}

/// Whether each block ends up with as many equations as it needs, and whether they were shared.
/// With `own`, each block also needs one that no other does.
fn search(t: &mut Tables, needed: fn(u32) -> u32, own: bool) -> (bool, bool) {
    t.search.clear();
    for block in 0..BLOCKS {
        t.search.add_block();
        if block + 1 < BLOCKS {
            t.search.add_edge(Label { id: block + 1 });
        }
    }
    let mut fits = t.search.begin(&mut t.entries);
    while let Next::Walk { block } = t.search.next_block() {
        t.state.needs.load(0, &t.entries, block);
        t.state.needs.load_also(&t.entries, block);
        if own {
            t.state.needs.add(value(BLOCKS + block.id));
        }
        for n in (0..needed(block.id)).rev() {
            t.state.needs.add(value(n));
        }
        fits &= t.search.keep(&mut t.entries, block, &t.state.needs);
    }
    for id in 0..BLOCKS {
        t.state.needs.load(0, &t.entries, Label { id });
        t.state.needs.load_also(&t.entries, Label { id });
        let had = t.state.needs.len;
        if own {
            t.state.needs.add(value(BLOCKS + id));
        }
        for n in 0..needed(id) {
            t.state.needs.add(value(n));
        }
        fits &= had == needed(id) as usize + own as usize && t.state.needs.len == had;
    }
    (fits, t.search.shares)
}

fn main() {
    let t: &mut Tables = (unsafe { fresh_pages::zeroed(size_of::<Tables>()) }).expect(
        "room for the tables",
    );
    println!("few: {:?}", search(t, |block| block % 100, false));
    for own in [false, true] {
        println!("more: {:?}", search(t, |block| block, own));
        println!("fewer: {:?}", search(t, |block| BLOCKS - block, own));
    }
}
