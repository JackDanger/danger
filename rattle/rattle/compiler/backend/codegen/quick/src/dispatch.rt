// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Puts a binary search before each long chain of tests of one value against constants.
//!
//! The chain stays as it is. The search jumps to the test that is going to succeed, or past all.

ghost { from Rattle.flat.specs.Deciding use Betters, IsReady };
ghost {
  from Rattle.flat.specs.Dispatching use
    CanCheck, HasAdded, HasAppended, HasCopied, HasRenumbered, HasTables, IsInserted, MayCopy,
    MayInsert, renumbered, searches_of
};
ghost { from Rattle.flat.specs.Passes.Inserting use moved };
ghost { from Rattle.flat_ir.specs.Program use has_third };

mod check;
mod plan;

use crate::builder::{Builder, Target, UNAIMED};
use crate::improve::prune::Pruner;
use crate::table::Table;
pub use check::has_room;
use flat_ir::*;
use limits::{FEWEST_SEARCHED_KEYS, FEWEST_SHARED_KEYS};
pub use plan::{Head, Plan};

#[derive(Drop)]
pub struct Dispatcher {
    plan: Plan,
    /// For each label, the start of a chain on whose way it is.
    stops: Table<u32>,
    ops: Table<Op>,
    pruner: Pruner,
}

impl Dispatcher {
    pub fn new() -> Dispatcher {
        Dispatcher {
            plan: Plan::new(),
            stops: Table::new(),
            ops: Table::new(),
            pruner: Pruner::new(),
        }
    }

    pub fn run<level l>(&mut self, b: &mut Builder)
    where
        l >= 1,
        logic l
        requires { IsReady b.old }
        ensures { Betters b.old b.new }
    {
        // An arm's first test may be of another kind.
        let most = plan::most_tests(b);
        if most < FEWEST_SHARED_KEYS - 1 {
            return;
        }
        if self.plan.label_tests(b) {
            self.follow_plan(b);
        }
        if most < FEWEST_SEARCHED_KEYS {
            return;
        }
        if self.plan.make(b) {
            self.follow_plan(b);
            // An arm that only the search reaches needn't test its key again.
            self.pruner.run(b);
        }
    }

    fn follow_plan<level l>(&mut self, b: &mut Builder)
    where
        l >= 1,
        logic l
        requires { CanCheck b.old self.old.plan }
        ensures { Betters b.old b.new }
    {
        if check::may_insert(b, &self.plan, &mut self.stops) {
            insert(b, &self.plan, &mut self.ops);
        }
    }
}

pub fn insert(b: &mut Builder, plan: &Plan, ops: &mut Table<Op>)
    requires { MayInsert b.old plan.now }
    ensures { IsInserted b.old b.new plan.now }
{
    copy(b, plan, ops);
    renumber_loops(b, plan);
    add_labels(b, plan.landings.len());
    std::mem::swap(ops, &mut b.ops);
}

/// Writes the searches, and the old operations under their new names.
fn copy(b: &Builder, plan: &Plan, ops: &mut Table<Op>)
    requires { MayCopy b.now plan.now }
    ensures { HasCopied b.now plan.now ops.new (length b.now.ops) }
{
    ops.clear();
    for position in 0..b.position() {
        append(plan, plan.head(position), ops);
        ops.push(moved(plan, b.at(position)));
    }
}

#[inline(always)]
fn append(plan: &Plan, head: Head, ops: &mut Table<Op>)
    requires {
        ((head.offset + head.len ≤ length plan.now.ops) ⊎ (head.len ≡ 0))
        × (length plan.now.ops < 2 ^ 31)
    }
    ensures { HasAppended ops.old ops.new plan.now head head.len }
{
    for index in 0..head.len {
        ops.push(plan.ops.item(head.offset + index));
    }
}

#[inline(always)]
pub fn moved(plan: &Plan, op: Op) -> Op
    requires {
        HasTables plan.now
        × ((op.a < length plan.now.heads) × (op.b < length plan.now.heads))
        × (has_third op.kind ≡ true → op.c < length plan.now.heads)
    }
    ensures { result ≡ moved (searches_of plan.now) op }
{
    let (a, b) = (plan.shifted(op.a), plan.shifted(op.b));
    let c = if has_third(op.kind) {
        plan.shifted(op.c)
    } else {
        op.c
    };
    Op { a, b, c, ..op }
}

fn renumber_loops(b: &mut Builder, plan: &Plan)
    requires { HasTables plan.now × (length plan.now.heads ≡ length b.old.ops) }
    ensures { HasRenumbered b.old b.new plan.now (length b.old.targets) }
{
    let end = b.position();
    b.latest_loop = plan.shifted(b.latest_loop.min(end));
    for label in 0..b.targets.len() {
        let target = renumbered(plan, b.targets.item(label), end);
        b.targets.put(label, target);
    }
}

#[inline(always)]
fn renumbered(plan: &Plan, target: Target, end: u32) -> Target
    requires { HasTables plan.now × (length plan.now.heads ≡ end) }
    ensures { result ≡ renumbered plan.now end target }
{
    if target.first < end {
        let first = plan.shifted(target.first);
        Target { first, ..target }
    } else {
        target
    }
}

fn add_labels(b: &mut Builder, count: u32)
    requires { length b.old.targets + count < 2 ^ 31 }
    ensures { HasAdded b.old b.new count }
{
    b.targets.grow(b.targets.len() + count, UNAIMED);
}
