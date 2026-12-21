// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A register that one block alone writes, above all the blocks that read it, needs no phi. If it
//! keeps one name, nothing asks where it is live. A function with too many long lives for the
//! table of liveness leaves such registers out of it.

ghost { from Rattle.mid.types use Func };
ghost { from Rattle.mid_flow.specs.Entries use EntriesFound };
ghost { from Rattle.mid_flow.specs.Flow use Flowing, Linked };
ghost { from Rattle.mid_flow.specs.Sets use LiveSized };
ghost { from Rattle.simplify.specs.Kept use Good };

use mid::Func;
use mid_flow::dom::Dom;
use mid_flow::graph::Graph;
use mid_flow::live::Live;

/// The places in the dominator tree's preorder of a block, and of the first that isn't under it.
#[derive(Clone, Copy)]
struct Reach {
    own: u64,
    end: u64,
}

fn reach(g: &Graph, dom: &Dom, rank: u32) -> Reach
    requires { Linked g.now × (rank < g.now.norder) }
{
    let block = g.order[rank as usize].id as usize;
    let own = dom.first[block] as u64;
    Reach {
        own,
        end: own + dom.size[block] as u64,
    }
}

/// Of one word of numbers, those that one block writes, and that block's reach.
#[derive(Drop)]
struct Writers {
    once: u64,
    reach: [Reach; 64],
}

fn writers(live: &Live, g: &Graph, dom: &Dom, word: usize) -> Writers
    requires {
        (f : Func) × Flowing f g.now
        × EntriesFound live.now g.now f
        × (word < live.now.stride)
    }
{
    let (mut once, mut twice) = (0u64, 0u64);
    let mut reaches = [Reach { own: 0, end: 0 }; 64];
    let mut link = live.entries.first_use(word);
    while link != 0 {
        let it = live.entries.use_at(link);
        twice |= once & it.writes;
        once |= it.writes;
        let mut left = it.writes;
        while left != 0 {
            reaches[u64::trailing_zeros(left) as usize] = reach(g, dom, it.rank);
            left &= left - 1;
        }
        link = it.next;
    }
    Writers {
        once: once & !twice,
        reach: reaches,
    }
}

/// Those whose writer lies above each block that reads them first.
fn dominated(live: &Live, g: &Graph, dom: &Dom, word: usize) -> u64
    requires {
        (f : Func) × Flowing f g.now
        × EntriesFound live.now g.now f
        × (word < live.now.stride)
    }
{
    let writers = writers(live, g, dom, word);
    let mut found = writers.once;
    let mut link = live.entries.first_use(word);
    while link != 0 {
        let it = live.entries.use_at(link);
        let reader = reach(g, dom, it.rank).own;
        let mut left = it.reads & found;
        while left != 0 {
            let bit = u64::trailing_zeros(left);
            let writer = writers.reach[bit as usize];
            if reader <= writer.own || writer.end <= reader {
                found &= !(1 << bit);
            }
            left &= left - 1;
        }
        link = it.next;
    }
    found
}

/// As `Live::fill_entries`, with a second try.
pub fn fill_entries(live: &mut Live, g: &Graph, dom: &Dom, f: &Func)
    requires { Good f.now × Flowing f.now g.now × LiveSized live.old }
    ensures { EntriesFound live.new g.now f.now }
{
    live.fill_entries(g, f);
    if !live.entries.full {
        return;
    }
    for word in 0..live.stride {
        let found = dominated(live, g, dom, word);
        live.leave_out(word, found);
    }
    live.settle_entries(g, f);
}
