// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether two functions have one graph, so that what was found of one holds of the other.

ghost { from Rattle.mid.specs.Edges use EdgeIn, Edged, EdgesFit, edge_at, edge_count };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid_flow.specs.Same use SameEdges };
ghost { from RattleLemmas.Tests use Passes as T };

use mid::{Func, Term};
use mid_func::regs::{edge, edges};

/// Whether both have the same blocks, with the same edges in the same order.
pub fn same_edges(f: &Func, g: &Func) -> bool
    requires { Sized f.now × Edged f.now × Sized g.now × Edged g.now }
    ensures { T result → SameEdges f.now g.now }
{
    if f.nblocks != g.nblocks {
        return false;
    }
    for b in 0..f.nblocks {
        if !same_ends(f, g, &f.blocks[b].term, &g.blocks[b].term) {
            return false;
        }
    }
    true
}

fn same_ends(f: &Func, g: &Func, a: &Term, b: &Term) -> bool
    requires {
        EdgesFit a.now
        × EdgesFit b.now
        × ((k : ℕ) → k < edge_count a.now → EdgeIn a.now k)
        × ((k : ℕ) → k < edge_count b.now → EdgeIn b.now k)
    }
    ensures {
        T result
        → (edge_count b.now ≡ edge_count a.now)
          × ((k : ℕ) → k < edge_count a.now → edge_at g.now b.now k ≡ edge_at f.now a.now k)
    }
{
    match *a {
        Term::Jump { to } => match *b {
            Term::Jump { to: to2 } => to.id == to2.id,
            _ => same_each(f, g, a, b),
        },
        Term::Branch { yes, no, .. } => match *b {
            Term::Branch {
                yes: yes2,
                no: no2,
                ..
            } => yes.id == yes2.id && no.id == no2.id,
            _ => same_each(f, g, a, b),
        },
        _ => same_each(f, g, a, b),
    }
}

fn same_each(f: &Func, g: &Func, a: &Term, b: &Term) -> bool
    requires {
        EdgesFit a.now
        × EdgesFit b.now
        × ((k : ℕ) → k < edge_count a.now → EdgeIn a.now k)
        × ((k : ℕ) → k < edge_count b.now → EdgeIn b.now k)
    }
    ensures {
        T result
        → (edge_count b.now ≡ edge_count a.now)
          × ((k : ℕ) → k < edge_count a.now → edge_at g.now b.now k ≡ edge_at f.now a.now k)
    }
{
    let count = edges(a);
    if count != edges(b) {
        return false;
    }
    for k in 0..count {
        if edge(f, a, k).id != edge(g, b, k).id {
            return false;
        }
    }
    true
}
