// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blocks and loops that are open in the output.

ghost {
  from Rattle.mir_optimizer.specs.Control.Blocks use
    Exits, IsInnermost, LeadsTo, Pops, Pushes, points_of
};
ghost { from RattleLemmas.Options use MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };

use super::points::PointId;
use crate::table::Table;

#[derive(Clone, Copy)]
struct Block {
    /// Where an exit from it leads.
    point: PointId,
    has_exit: bool,
}

#[derive(Drop)]
pub struct Blocks {
    /// The outermost comes first.
    stack: Table<Block>,
}

impl Blocks {
    pub fn new() -> Self
        ensures { result.stack ≡ [] }
    {
        Blocks {
            stack: Table::new(),
        }
    }

    pub fn open(&mut self, point: PointId)
        ensures pushes { Pushes self.old self.new }
        ensures points { points_of self.new ≡ points_of self.old ++ [ point ] }
    {
        self.stack.push(Block {
            point,
            has_exit: false,
        });
    }

    /// Says whether anything exited from it.
    pub fn close(&mut self, point: PointId) -> bool
        requires { IsInnermost self.old point }
        ensures pops { Pops self.old self.new point result }
        ensures points { points_of self.old ≡ points_of self.new ++ [ point ] }
    {
        self.stack.pop().unwrap().has_exit
    }

    /// The depth of an exit to the point.
    pub fn exit(&mut self, point: PointId) -> u32
        requires { IsIn point (points_of self.old) }
        ensures { Exits self.old self.new point result }
    {
        let depth = self.depth_of(point).unwrap();
        let index = self.stack.from_end(depth);
        self.stack.put(
            index,
            Block {
                point,
                has_exit: true,
            },
        );
        depth
    }

    pub fn leads_to(&self, point: PointId) -> bool
        ensures { IsTrue result → IsIn point (points_of self.now) }
    {
        self.depth_of(point).is_some()
    }

    fn depth_of(&self, point: PointId) -> Option<u32>
        ensures {
            MatchOption result (¬ (IsIn point (points_of self.now))) (LeadsTo self.now point)
        }
    {
        for depth in 0..self.stack.len() {
            if self.stack.item(self.stack.from_end(depth)).point == point {
                return Some(depth);
            }
        }
        None
    }
}
