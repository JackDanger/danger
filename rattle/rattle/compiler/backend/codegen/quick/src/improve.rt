// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Passes that change which way a run goes.

ghost { from Rattle.flat.specs.Deciding use Betters, IsReady };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_rules.specs.Knowing use AreAvailable };
ghost { from RattleLemmas.Tests use IsTrue };

mod available;
mod dead_ends;
pub mod decide;
pub mod prune;
pub mod recall;
pub mod shortcut;
pub mod thread;
pub mod unroll;

use crate::builder::Builder;
use crate::promote::Promoter;
use available::Ways;
use decide::Decider;
use flat_ir::Op;
use limits::{ALWAYS_REBUILT, REBUILT_PER_WAY};
use thread::Threader;

#[derive(Drop)]
pub struct Steering {
    decider: Decider,
    threader: Threader,
    ways: Ways,
}

impl Steering {
    pub fn new() -> Steering {
        Steering {
            decider: Decider::new(),
            threader: Threader::new(),
            ways: Ways::new(),
        }
    }

    /// A way around a test knows more than the code that it copies, so another build folds it. This
    /// says whether the builder still holds the function.
    pub fn run<level l>(&mut self, promoter: &mut Promoter, b: &mut Builder) -> bool
    where
        l >= 1,
        logic l
        requires { IsReady b.old }
        ensures { IsTrue result → Betters b.old b.new }
    {
        self.decider.run(b, true);
        if !self.thread(promoter, b) {
            return false;
        }
        if !self.decider.has_waited() {
            return true;
        }
        self.decider.run(b, false);
        self.build_for(self.decider.packed(), promoter, b)
    }

    fn thread<level l>(&mut self, promoter: &mut Promoter, b: &mut Builder) -> bool
    where
        l >= 1,
        logic l
        requires { IsReady b.old }
        ensures { IsTrue result → Betters b.old b.new }
    {
        self.threader.run(b);
        let ways = self.threader.ways_written();
        self.build_for(ways.saturating_add(self.decider.packed()), promoter, b)
    }

    fn build_for<level l>(&mut self, gains: u32, promoter: &mut Promoter, b: &mut Builder) -> bool
    where
        l >= 1,
        logic l
        requires { IsReady b.old }
        ensures { IsTrue result → Betters b.old b.new }
    {
        if !is_worth_a_build(b, gains) || !self.ways.are_available(b) {
            return true;
        }
        build_again(promoter, b)
    }
}

/// The cost grows with the function, and the gain with the ways, and with the words that a
/// decided span puts together for the code after it to take apart.
fn is_worth_a_build(b: &Builder, ways: u32) -> bool {
    let room = ways.saturating_mul(REBUILT_PER_WAY);
    ways > 0 && b.position() <= room.saturating_add(ALWAYS_REBUILT)
}

fn build_again<level l>(promoter: &mut Promoter, b: &mut Builder) -> bool
where
    l >= 1,
    logic l
    requires { IsReady b.old × AreAvailable (program_of b.old) }
    ensures { IsTrue result → Betters b.old b.new }
{
    if !promoter.again_all(b) {
        return false;
    }
    b.forget_links();
    true
}

/// The fields that differ most often come first.
#[inline]
fn is_same(op: Op, other: Op) -> bool
    ensures { IsTrue result → op ≡ other }
{
    op.a == other.a
        && op.kind == other.kind
        && op.d == other.d
        && op.b == other.b
        && op.c == other.c
        && op.x == other.x
        && op.width == other.width
        && op.class == other.class
}
