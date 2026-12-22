// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an instance reaches, and which instances call each other in a cycle. Neither depends on who
//! asks, so the answers are kept.

ghost { from Rattle.specializer.specs.Internal.Ids use AreMarks, IsGraph, IsLink, StepBelow };
ghost { from Rattle.specializer.specs.Internal.Terms.Ids use AreBelow };
ghost { from RattleLemmas.Options use IfSome };

use crate::graph::{Edge, Plans, RecordId};
use crate::table::{NONE, Table};

#[derive(Clone, Copy)]
struct Mark {
    /// The latest search that has reached it.
    search: u32,
    /// That of its term, once a search has seen its callees.
    hash: u64,
    /// The price of all that it reaches, itself included, or `NONE`.
    reach: u32,
    /// That price is more than this.
    floor: u32,
    /// The same for each member of a cycle. It is `NONE` until the cycle has been found.
    leader: RecordId,
    is_in_cycle: bool,
    /// While its cycle is looked for, its position in `open`, and the least one that it reaches.
    position: u32,
    least: u32,
    /// For a leader, a bit for each class of fuel at which it has been bought.
    classes: u32,
    /// The latest purchase that has paid for a share of it, and that share's class.
    payer: u32,
    class: u32,
}

const UNMARKED: Mark = Mark {
    search: 0,
    hash: 0,
    reach: NONE,
    floor: 0,
    leader: NONE,
    is_in_cycle: false,
    position: NONE,
    least: NONE,
    classes: 0,
    payer: 0,
    class: NONE,
};

/// A function's own purchase has no class, and isn't remembered.
#[never_panics]
fn bit_of(class: u32) -> u32 {
    1u32.checked_shl(class).unwrap_or(0)
}

/// An instance whose callees are being searched for cycles.
#[derive(Clone, Copy)]
struct Step {
    id: RecordId,
    next_edge: u32,
}

#[derive(Drop)]
pub struct Survey {
    /// It only grows when a function runs short of fuel.
    marks: Table<Mark>,
    search: u32,
    /// What the latest search has reached, and those of them whose callees it has yet to see.
    pub reached: Table<RecordId>,
    pending: Table<RecordId>,
    /// The instances whose cycles haven't been closed.
    open: Table<RecordId>,
    steps: Table<Step>,
    ghost has_marks: { AreMarks marks },
    ghost has_reached: { AreBelow reached (length marks) },
    ghost has_pending: { AreBelow pending (length marks) },
    ghost has_open: { AreBelow «open» (length marks) },
    ghost has_steps: { StepBelow steps (length marks) },
}

impl Survey {
    #[never_panics]
    pub fn new() -> Self
        ensures { length result.marks ≡ 0 }
    {
        Survey {
            marks: Table::new(),
            search: 0,
            reached: Table::new(),
            pending: Table::new(),
            open: Table::new(),
            steps: Table::new(),
        }
    }

    /// There are this many records now.
    #[never_panics]
    pub fn cover(&mut self, count: u32)
        requires { length self.old.marks ≤ count }
        ensures { length self.new.marks ≡ count }
    {
        self.marks.grow(count, UNMARKED);
    }

    /// Whether it is known to reach more than this. It may not have a mark yet.
    #[never_panics]
    pub fn exceeds(&self, id: RecordId, price: u32) -> bool {
        if id >= self.marks.len() {
            return false;
        }
        let mark = self.marks.item(self.leader(id));
        mark.floor >= price || (mark.reach != NONE && mark.reach > price)
    }

    /// The price of all that it reaches, or `NONE` if that isn't known.
    #[never_panics]
    pub fn reach(&self, id: RecordId) -> u32
        requires { id < length self.now.marks }
    {
        self.marks.item(self.leader(id)).reach
    }

    /// `NONE` says that it reaches more than `limit`.
    #[never_panics]
    pub fn note_reach(&mut self, id: RecordId, reach: u32, limit: u32)
        requires { id < length self.old.marks }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let leader = self.leader(id);
        let mark = self.marks.item(leader);
        let floor = mark.floor.max(if reach == NONE { limit } else { 0 });
        let reach = mark.reach.min(reach);
        self.set(
            leader,
            Mark {
                reach,
                floor,
                ..mark
            },
        );
    }

    /// The member that stands for its cycle, or else itself.
    #[never_panics]
    fn leader(&self, id: RecordId) -> RecordId
        requires { id < length self.now.marks }
        ensures { result < length self.now.marks }
    {
        let leader = self.marks.item(id).leader;
        if leader == NONE { id } else { leader }
    }

    /// A purchase that couldn't have found the cycle mustn't rely on it.
    #[never_panics]
    pub fn leader_if(&self, knows_cycle: bool, id: RecordId) -> RecordId
        requires { id < length self.now.marks }
        ensures { result < length self.now.marks }
    {
        if knows_cycle { self.leader(id) } else { id }
    }

    #[never_panics]
    pub fn is_in_other_cycle(&self, id: RecordId, leader: RecordId) -> bool
        requires { id < length self.now.marks }
    {
        let mark = self.marks.item(id);
        mark.is_in_cycle && mark.leader != leader
    }

    #[never_panics]
    pub fn is_bought(&self, id: RecordId, class: u32) -> bool
        requires { id < length self.now.marks }
    {
        self.marks.item(id).classes & bit_of(class) != 0
    }

    #[never_panics]
    pub fn note_bought(&mut self, id: RecordId, class: u32)
        requires { id < length self.old.marks }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let mark = self.marks.item(id);
        let classes = mark.classes | bit_of(class);
        self.set(id, Mark { classes, ..mark });
    }

    /// The class of the share that this purchase has paid for, or `NONE`.
    #[never_panics]
    pub fn class_paid(&self, id: RecordId, payer: u32) -> u32
        requires { id < length self.now.marks }
    {
        let mark = self.marks.item(id);
        if mark.payer == payer {
            mark.class
        } else {
            NONE
        }
    }

    #[never_panics]
    pub fn note_paid(&mut self, id: RecordId, payer: u32, class: u32)
        requires { id < length self.old.marks }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let mark = self.marks.item(id);
        self.set(
            id,
            Mark {
                payer,
                class,
                ..mark
            },
        );
    }

    #[never_panics]
    fn set(&mut self, id: RecordId, mark: Mark)
        requires { (id < length self.old.marks) × IsLink mark.leader (length self.old.marks) }
        ensures marks { length self.new.marks ≡ length self.old.marks }
        ensures open { self.new.«open» ≡ self.old.«open» }
    {
        self.marks.put(id, mark);
    }

    // Searching

    #[never_panics]
    pub fn start(&mut self, first: RecordId)
        requires { first < length self.old.marks }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        self.search = self.search.wrapping_add(1);
        self.reached.clear();
        self.pending.clear();
        self.add(first);
    }

    /// Says whether this search hadn't reached it.
    #[never_panics]
    fn add(&mut self, id: RecordId) -> bool
        requires { id < length self.old.marks }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let (mark, search) = (self.marks.item(id), self.search);
        if mark.search == search {
            return false;
        }
        self.set(id, Mark { search, ..mark });
        self.reached.push(id);
        self.pending.push(id);
        true
    }

    /// Gives what they add to the price. The hash is that of the caller's term.
    #[never_panics]
    pub fn add_callees(
        &mut self,
        plans: &Plans,
        edges: &Table<Edge>,
        caller: RecordId,
        hash: u64,
    ) -> u32
        requires caller { caller < length self.old.marks }
        requires graph { IsGraph plans.now.all edges.now (length self.old.marks) }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let mark = self.marks.item(caller);
        self.set(caller, Mark { hash, ..mark });
        let (calls, mut total) = (plans.get(caller).edges, 0u32);
        for index in calls.start..edges.end_of(calls) {
            let callee = edges.item(index).callee;
            let price = plans.get(callee).price;
            if price > 0 && self.add(callee) {
                total = total.saturating_add(price);
            }
        }
        total
    }

    #[never_panics]
    pub fn next_pending(&mut self) -> Option<RecordId>
        ensures marks { self.new.marks ≡ self.old.marks }
        ensures is_record { IfSome result λ id. id < length self.old.marks }
    {
        self.pending.pop()
    }

    // Cycles

    /// Finds the cycles among all that it reaches, which has been explored.
    #[never_panics]
    pub fn find_cycles(&mut self, plans: &Plans, edges: &Table<Edge>, first: RecordId)
        requires first { first < length self.old.marks }
        requires graph { IsGraph plans.now.all edges.now (length self.old.marks) }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        if self.marks.item(first).leader == NONE {
            self.enter(plans, first);
        }
        while let Some(step) = self.take_step() {
            if step.next_edge < edges.end_of(plans.get(step.id).edges) {
                self.follow(plans, step, edges.item(step.next_edge).callee);
            } else {
                self.leave(step.id);
            }
        }
    }

    #[never_panics]
    fn take_step(&mut self) -> Option<Step>
        ensures marks { self.new.marks ≡ self.old.marks }
        ensures is_record { IfSome result λ it. it.id < length self.old.marks }
    {
        self.steps.pop()
    }

    #[never_panics]
    fn enter(&mut self, plans: &Plans, id: RecordId)
        requires { (id < length self.old.marks) × (id < length plans.now.all) }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let (mark, position) = (self.marks.item(id), self.open.len());
        let least = position;
        self.set(
            id,
            Mark {
                position,
                least,
                ..mark
            },
        );
        self.open.push(id);
        let next_edge = plans.get(id).edges.start;
        self.steps.push(Step { id, next_edge });
    }

    #[never_panics]
    fn follow(&mut self, plans: &Plans, step: Step, callee: RecordId)
        requires step { step.id < length self.old.marks }
        requires callee { (callee < length self.old.marks) × (callee < length plans.now.all) }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let next_edge = step.next_edge.wrapping_add(1);
        self.steps.push(Step { next_edge, ..step });

        let mark = self.marks.item(callee);
        if plans.get(callee).price == 0 || mark.leader != NONE {
            return;
        }
        if mark.position == NONE {
            return self.enter(plans, callee);
        }
        self.lower(step.id, mark.position, callee == step.id);
    }

    #[never_panics]
    fn lower(&mut self, id: RecordId, reached: u32, calls_itself: bool)
        requires { id < length self.old.marks }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let mark = self.marks.item(id);
        let (least, is_in_cycle) = (mark.least.min(reached), mark.is_in_cycle | calls_itself);
        self.set(
            id,
            Mark {
                least,
                is_in_cycle,
                ..mark
            },
        );
    }

    /// All its callees have been followed.
    #[never_panics]
    fn leave(&mut self, id: RecordId)
        requires { id < length self.old.marks }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let mark = self.marks.item(id);
        if mark.least == mark.position {
            return self.close(id, mark.position);
        }
        // Its caller is in its cycle, and is the next to go on.
        if let Some(caller) = self.take_step() {
            self.steps.push(caller);
            self.lower(caller.id, mark.least, false);
        }
    }

    /// The members are open from this position on. Their leader has the least hash, so it doesn't
    /// depend on where the search began.
    #[never_panics]
    fn close(&mut self, first: RecordId, position: u32)
        requires { first < length self.old.marks }
        ensures { length self.new.marks ≡ length self.old.marks }
    {
        let (mut leader, mut reach, mut floor) = (first, NONE, 0);
        let mut are_several = false;
        'choosing: for index in position..self.open.len() {
            let member = self.open.item(index);
            let mark = self.marks.item(member);
            reach = reach.min(mark.reach);
            floor = floor.max(mark.floor);
            are_several |= member != first;
            if mark.hash < self.marks.item(leader).hash {
                leader = member;
            }
        }
        'marking: for index in position..self.open.len() {
            let member = self.open.item(index);
            let mark = self.marks.item(member);
            let is_in_cycle = mark.is_in_cycle | are_several;
            self.set(
                member,
                Mark {
                    reach,
                    floor,
                    leader,
                    is_in_cycle,
                    ..mark
                },
            );
        }
        self.open.truncate(position);
    }
}
