// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Threads plan the tree together. Each sorts its own part of one list, in place.
//!
//! Any plan gives a right picture, as long as its list loses no thing.

use crate::crowd::FEWEST;
use crate::cuts::{Cut, Hint};
use crate::prices::Price;
use kernel::LANES;
use optics::Thing;
use std::thread;

ghost { from Rattle.fast.specs.Plans use AreParts, IsAmong };
ghost { from Rattle.fast.specs.Trees use Lists };

/// After this many cuts a group is simply halved, so that no scene makes a very deep tree.
const CUTS: u32 = 96;

/// A group's step comes after those of its left part and then of its right part.
#[derive(Drop)]
pub struct Plan {
    pub items: Vec<Item>,
    pub steps: Vec<Step>,
}

#[derive(Clone, Copy)]
pub struct Item {
    pub number: usize,
    pub hint: Hint,
}

/// What to do with a group of items.
#[derive(Clone, Copy)]
pub struct Step {
    /// The items in its left part, or 0 if it isn't cut.
    pub lefts: usize,
    /// The steps of its right part.
    pub skip: usize,
    /// The left part's share of 8 lanes, and then of 2 to 7. With 0, the group stays in one lane.
    pub shares: [u8; LANES],
    /// Whether that one lane leads to rows of balls, and not to a node.
    pub is_heap: bool,
}

#[derive(Clone, Copy)]
struct Planner {
    cuts: u32,
    worth_a_thread: usize,
    is_narrow: bool,
}

impl Plan {
    pub fn new(things: &[Thing]) -> Plan
        ensures { Lists result.items (length things.now) }
        total_if { 100 < this-call.lock_limit }
    {
        let (mut items, mut steps) = (Vec::with_capacity(things.len()), Vec::new());
        for number in 0..things.len() {
            items.push(Item {
                number,
                hint: Hint::of(things[number].shape),
            });
        }
        let (worth_a_thread, is_narrow) = (things.len() / 256 + 1000, things.len() < FEWEST);
        let planner = Planner {
            cuts: CUTS,
            worth_a_thread,
            is_narrow,
        };
        planner.plan(items.as_mut_slice(), &mut steps);
        Plan { items, steps }
    }
}

impl Planner {
    fn plan(self, items: &mut [Item], steps: &mut Vec<Step>) -> Price
        ensures { IsAmong items.old items.new }
        total_if { self.cuts + 2 < this-call.lock_limit }
    {
        if items.len() < 2 || Price::is_small(items) {
            return Price::uncut(items, self.is_narrow, steps);
        }
        let cut = Cut::best(items, self.cuts == CUTS);
        let (left, right) = split(items, cut, self.cuts > 0);
        let next = Planner {
            cuts: self.cuts.saturating_sub(1),
            ..self
        };
        let is_shared = self.cuts > 0 && left.len().min(right.len()) > self.worth_a_thread;
        let (first, second) = if is_shared {
            let mut more = Vec::new();
            let (a, b) = (&mut *steps, &mut more);
            let both = thread::join(
                move ||
                    total_if { next.cuts + 2 < this-call.lock_limit }
                { next.plan(left, a) },
                move ||
                    total_if { next.cuts + 2 < this-call.lock_limit }
                { next.plan(right, b) },
            );
            steps.append(&mut more);
            both
        } else {
            (next.plan(left, steps), next.plan(right, steps))
        };
        Price::both(first, second, cut.is_by_size(), steps)
    }
}

fn split(items: &mut [Item], cut: Cut, may_cut: bool) -> (&mut [Item], &mut [Item])
    requires { 2 ≤ length items.old }
    ensures { AreParts items result.0 result.1 }
{
    let (count, mut lefts) = (items.len(), 0);
    for i in 0..count {
        if cut.is_left(&items[i]) {
            items.swap(lefts, i);
            lefts += 1;
        }
    }
    // No cut divides things that are all alike.
    let middle = if may_cut && 0 < lefts && lefts < count {
        lefts
    } else {
        count / 2
    };
    items.split_at_mut(middle)
}
