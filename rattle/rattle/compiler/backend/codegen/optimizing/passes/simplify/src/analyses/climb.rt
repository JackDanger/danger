// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A walk up the edges into blocks, through a few joins.

ghost { from Rattle.mid_flow.specs.Flow use Linked, len_at };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Bounds.Climbing use AreIn, Fits, work };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use ids::Label;
use mid_flow::graph::Graph;
use shallow::FixedStack;

/// A block whose edges from `nth` up to `ways` are still to come.
#[derive(Clone, Copy)]
pub struct Join<V: Copy> {
    block: Label,
    nth: u32,
    ways: u32,
    /// How many joins may be entered above this one.
    left: usize,
    value: V,
}

#[derive(Clone, Copy)]
pub struct Edge<V: Copy> {
    pub from: Label,
    pub to: Label,
    /// What `to` was entered with.
    pub value: V,
}

/// Gives each edge before those above it, with at most `N` joins entered one above another. A loop
/// over it has `work` as its measure.
#[derive(Drop)]
pub struct Climb<V: Copy, const N: usize> {
    joins: FixedStack<Join<V>, N>,
    /// How many joins may be entered above the last edge. It is 0 once one has been.
    left: usize,

    ghost fits: { Fits N joins left },
}

impl<V: Copy, const N: usize> Climb<V, N> {
    #[inline]
    pub fn new() -> Self
        ensures { result.joins ≡ [] }
    {
        Climb {
            joins: FixedStack::new(),
            left: N,
        }
    }

    #[inline]
    pub fn may_enter(&self) -> bool
        ensures { T result → 0 < self.now.left }
    {
        self.left > 0
    }

    /// The first `ways` edges into the block come next.
    #[inline]
    pub fn enter(&mut self, block: Label, ways: u32, value: V)
        requires { 0 < self.old.left }
        ensures kept {
            (g : Graph)
            → AreIn g self.old.joins
            → InOrder g block.id
            → ways ≤ len_at g block.id
            → AreIn g self.new.joins
        }
        ensures shrinks { work self.new.joins self.new.left ≤ work self.old.joins self.old.left }
    {
        if ways > 0 {
            self.joins.push(Join {
                block,
                nth: 0,
                ways,
                left: self.left - 1,
                value,
            });
        }
        self.left = 0;
    }

    #[inline]
    pub fn next(&mut self, g: &Graph) -> Option<Edge<V>>
        requires { Linked g.now × AreIn g.now self.old.joins }
        ensures kept { AreIn g.now self.new.joins }
        ensures ends { IfSome result λ it. InOrder g.now it.from.id × InOrder g.now it.to.id }
        ensures shrinks {
            IfSome result λ _. work self.new.joins self.new.left < work self.old.joins self.old.left
        }
    {
        let join = self.joins.pop()?;
        let edge = Edge {
            from: g.pred(join.block, join.nth),
            to: join.block,
            value: join.value,
        };
        self.left = join.left;
        let nth = join.nth + 1;
        if nth < join.ways {
            self.joins.push(Join { nth, ..join });
        }
        Some(edge)
    }
}
