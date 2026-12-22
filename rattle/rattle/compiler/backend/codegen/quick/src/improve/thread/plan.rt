// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looks for ways around tests. `check.rt` has the last word.

ghost { from Rattle.flat.specs.Deciding use IsReady };
ghost { from Rattle.flat.specs.Dispatching use IsWithin };
ghost { from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed };
ghost { from Rattle.flat.specs.Pruning use AreInside };
ghost { from Rattle.flat.specs.Threading use AddsFew, CanSearch, CanVerify, IsAtWork, IsNear };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use super::lives::Lives;
use super::picks::{Ahead, Picks, first_set, has_candidate};
use super::walk::{Walk, is_simple, is_still, later, place_after};
use crate::builder::Builder;
use crate::dispatch::Plan;
use crate::improve::dead_ends::DeadEnds;
use crate::table::Table;
use flat_ir::*;
use limits::{MAX_WAY_COPIES, MAX_WAY_STEPS};

/// Where a way may end.
#[derive(Clone, Copy)]
struct Exit {
    position: u32,
    /// How many new operations come before the jump.
    len: u32,
    /// `NONE` if the test at `branch` has to be made earlier, and a new label follows.
    label: Label,
    branch: u32,
}

/// The values that are computed just before a test.
#[derive(Clone, Copy)]
struct Segment {
    is_open: bool,
    /// `NONE` until the first.
    start: u32,
    len: u32,
    latest: u32,
}

const CLOSED: Segment = Segment {
    is_open: false,
    start: NONE,
    len: 0,
    latest: 0,
};

#[derive(Drop)]
pub struct Search {
    /// The `value` of a head is where its way ends.
    pub plan: Plan,
    pub lives: Lives,
    /// The positions after the start of a segment, up to its test.
    pub are_inside: Table<bool>,
    pub are_dropped: Table<bool>,
    /// The new label and the test of the segment that starts here.
    hoists: Table<(Label, u32)>,
    /// The variables on which a later test depends.
    are_tested: Table<bool>,
    pub picks: Picks,
    /// The end of the latest span for which conditional moves stand, or `NONE` if none may.
    pub picked_to: u32,
    /// How many ways around tests the plan has.
    pub ways: u32,
}

/// What a first look at a function promises.
#[derive(Clone, Copy)]
pub struct Survey {
    has_way: bool,
    may_pick: bool,
}

impl Survey {
    pub fn has_start(self, b: &Builder) -> bool
        requires { IsReady b.now }
    {
        self.has_way || self.may_pick && has_candidate(b)
    }
}

impl Search {
    pub fn new() -> Search {
        Search {
            plan: Plan::new(),
            lives: Lives::new(),
            are_inside: Table::new(),
            are_dropped: Table::new(),
            hoists: Table::new(),
            are_tested: Table::new(),
            picks: Picks::new(),
            picked_to: 0,
            ways: 0,
        }
    }

    pub fn survey(&mut self, b: &Builder, dead_ends: &mut DeadEnds) -> Survey
        requires { IsIndexed b.now }
        ensures tested { length self.new.are_tested ≡ length b.now.variables }
        ensures inside { AreInside b.now dead_ends.new }
    {
        dead_ends.begin(b);
        self.are_tested.fill(b.variables.len(), false);
        let (mut has_way, mut may_pick) = (false, false);
        let (mut position, mut ahead, mut is_clear) = (b.position(), Ahead::Other, false);
        while position > 1 {
            position -= 1;
            let op = b.at(position);
            ahead = ahead.before(op.kind);
            match op.kind {
                Kind::Unreachable => dead_ends.note_end(b, position - 1),
                Kind::Branch => {
                    dead_ends.note_branch(b, op.c, position);
                    may_pick |= ahead == Ahead::LastSet;
                    self.depend_on(b, op.a);
                    self.depend_on(b, op.b);
                }
                Kind::Set if self.are_tested.item(op.c) => {
                    self.depend_on(b, op.a);
                    let is_start = is_known(b, op.a);
                    may_pick |= is_start;
                    has_way |= is_clear && is_start;
                }
                _ => {}
            }
            is_clear = is_clear_from(op, is_clear);
        }
        Survey { has_way, may_pick }
    }

    #[inline(always)]
    fn depend_on(&mut self, b: &Builder, value: Value)
        requires {
            IsIndexed b.now
            × (value < length b.now.ops)
            × (length self.old.are_tested ≡ length b.now.variables)
        }
        ensures { length self.new.are_tested ≡ length b.now.variables }
    {
        let mut op = b.at(value);
        if op.kind == Kind::Extend {
            op = b.at(op.a);
        }
        if op.kind == Kind::Get {
            self.are_tested.put(op.c, true);
        }
    }

    /// Says whether there is any way.
    pub fn make(&mut self, b: &Builder, walk: &mut Walk, may_pick: bool) -> bool
        requires { IsReady b.now × (length self.old.are_tested ≡ length b.now.variables) }
        ensures can { IsTrue result → CanVerify b.now self.new }
        ensures again { length self.new.are_tested ≡ length b.now.variables }
    {
        self.plan.begin(b);
        self.lives.find(b);
        self.are_inside.fill(b.position() + 1, false);
        self.are_dropped.fill(b.position(), false);
        self.hoists.fill(b.position(), (NONE, 0));
        self.picks.begin(b);
        self.picked_to = if may_pick { 0 } else { NONE };
        self.ways = 0;
        let mut is_dead = false;
        for position in 0..b.position() {
            is_dead = self.visit(b, walk, position, is_dead);
            self.plan.place(position);
        }
        self.plan.place(b.position());
        self.plan.ops.len() > 0
    }

    /// Says whether no run comes to the next position.
    #[inline(always)]
    fn visit(&mut self, b: &Builder, walk: &mut Walk, position: u32, is_dead: bool) -> bool
        requires { CanSearch b.now self.old × (position < length b.now.ops) }
        ensures { CanSearch b.now self.new }
    {
        let (op, hoist) = (b.at(position), self.hoists.item(position));
        if op.kind == Kind::Label {
            position < self.picked_to && self.picked_to != NONE
        } else if hoist.0 != NONE {
            self.hoist(b, walk, position, hoist.0, hoist.1);
            false
        } else if !is_dead && self.may_start(b, op) {
            self.bypass(b, walk, position)
        } else if !is_dead && op.kind == Kind::Branch && position >= self.picked_to {
            self.pick(b, position)
        } else {
            is_dead
        }
    }

    #[inline(always)]
    fn may_start(&self, b: &Builder, op: Op) -> bool
        requires { CanSearch b.now self.now × HasNamed b.now op }
    {
        op.kind == Kind::Set && self.are_tested.item(op.c) && is_known(b, op.a)
    }

    /// A way around a later test comes first.
    fn pick(&mut self, b: &Builder, start: u32) -> bool
        requires { CanSearch b.now self.old × (start < length b.now.ops) }
        ensures { CanSearch b.now self.new }
    {
        let Some(set) = first_set(b, start) else {
            return false;
        };
        if self.are_dropped.item(start) || self.may_start(b, b.at(set)) || !self.plan.has_room() {
            return false;
        }
        let end = self.picks.pick(b, &mut self.plan, &self.lives, start, set);
        self.picked_to = self.picked_to.max(end);
        end > 0
    }

    fn bypass(&mut self, b: &Builder, walk: &mut Walk, start: u32) -> bool
        requires { CanSearch b.now self.old × (start < length b.now.ops) }
        ensures { CanSearch b.now self.new }
    {
        if !self.plan.has_room() {
            return false;
        }
        let offset = self.plan.ops.len();
        walk.begin(start, start + offset);
        walk.held.clear();
        let exit = self.find_exit(b, walk);
        let Some(exit) = exit else {
            self.plan.ops.truncate(offset);
            return false;
        };
        self.ways = self.ways.saturating_add(1);
        self.plan.ops.truncate(offset + exit.len);
        let label = self.label_of(b, exit);
        self.plan.ops.push(marker(Kind::Jump, label, 0));
        self.plan.end_at(start, exit.len + 1, offset, exit.position);
        true
    }

    fn label_of(&mut self, _b: &Builder, exit: Exit) -> Label
        requires {
            CanSearch _b.now self.old
            × (exit.position < length _b.now.ops)
            × (length self.old.plan.landings ≤ 2 ^ 30)
        }
        ensures {
            CanSearch _b.now self.new × (length self.new.plan.ops ≡ length self.old.plan.ops)
        }
    {
        if exit.label != NONE {
            return exit.label;
        }
        let label = self.hoists.item(exit.position).0;
        if label != NONE {
            return label;
        }
        let label = self.plan.label(exit.position);
        self.hoists.put(exit.position, (label, exit.branch));
        label
    }

    /// The last place from which the old code can go on.
    fn find_exit(&mut self, b: &Builder, walk: &mut Walk) -> Option<Exit>
        requires { IsAtWork b.now self.old walk.old × IsWithin self.old.plan 0 }
        ensures keeps {
            CanSearch b.now self.new
            × IsWithin self.new.plan 3
            × (self.new.plan.landings ≡ self.old.plan.landings)
        }
        ensures fits { IfSome result (IsNear b.now self.new) }
    {
        let (mut exit, mut segment, mut has_decided) = (None, CLOSED, false);
        for _step in 0..MAX_WAY_STEPS {
            let position = walk.position;
            if position >= b.position() || walk.index > MAX_WAY_COPIES || !self.plan.has_room() {
                break;
            }
            let op = b.at(position);
            let here = Exit {
                position,
                len: walk.index,
                label: op.c,
                branch: 0,
            };
            if op.kind == Kind::Label {
                exit = if has_decided && walk.latest < position {
                    Some(here)
                } else {
                    exit
                };
                segment = Segment {
                    is_open: true,
                    ..CLOSED
                };
            } else if op.kind == Kind::Jump || op.kind == Kind::Branch {
                let Some(is_taken) = is_taken(b, walk, op) else {
                    break;
                };
                has_decided |= op.kind == Kind::Branch;
                if is_taken && self.plan.places.item(op.c) == NONE {
                    return if has_decided && walk.latest != NONE {
                        Some(here)
                    } else {
                        exit
                    };
                } else if !is_taken && self.may_hoist(b, segment, position) {
                    exit = Some(Exit {
                        position: segment.start,
                        len: segment.len,
                        label: NONE,
                        branch: position,
                    });
                }
                segment = CLOSED;
            } else if !is_still(op) {
                segment = with_next(segment, walk, op);
                if !self.repeat(b, walk, op) {
                    break;
                }
                continue;
            }
            if !walk.skip(b, &self.plan) {
                break;
            }
        }
        exit
    }

    /// Nothing past the test's label reads the segment's values.
    fn may_hoist(&self, b: &Builder, segment: Segment, branch: u32) -> bool
        requires { CanSearch b.now self.now × (branch < length b.now.ops) }
        ensures { IsTrue result → segment.start < branch }
    {
        if segment.start >= branch || segment.latest >= segment.start || segment.start == 0 {
            return false;
        }
        let op = b.at(branch);
        if op.kind != Kind::Branch {
            return false;
        }
        let Some(to) = place_after(b, &self.plan, op.c, branch) else {
            return false;
        };
        let mut latest = 0;
        for position in segment.start..branch {
            if is_simple(b.op(position)) {
                latest = later(latest, self.lives.last(b, position));
            }
        }
        latest < to
    }

    /// Writes a copy of the operation that the walk is at.
    fn repeat(&mut self, b: &Builder, walk: &mut Walk, op: Op) -> bool
        requires {
            (IsAtWork b.now self.old walk.old × IsWithin self.old.plan 0)
            × HasNamed b.now op
            × (walk.old.position < length b.now.ops)
        }
        ensures {
            IsAtWork b.now self.new walk.new × AddsFew b.now self.old self.new walk.old walk.new 3
        }
    {
        if !matches!(op.kind, Kind::Set | Kind::Frame) && !is_simple(op) {
            return false;
        }
        let Some(new) = self.copy(b, walk, op) else {
            return false;
        };
        self.plan.ops.push(new);
        walk.take(b, &self.plan, &self.lives, new)
    }

    /// The operation with new names for its operands.
    fn copy(&mut self, b: &Builder, walk: &mut Walk, op: Op) -> Option<Op>
        requires { IsAtWork b.now self.old walk.old × IsWithin self.old.plan 0 × HasNamed b.now op }
        ensures {
            IsAtWork b.now self.new walk.new
            × AddsFew b.now self.old self.new walk.old walk.new 2
            × (walk.new.position ≡ walk.old.position)
        }
    {
        let first = self.operand(b, walk, op.a)?;
        let second = self.operand(b, walk, op.b)?;
        Some(Op {
            a: first,
            b: second,
            ..op
        })
    }

    fn operand(&mut self, b: &Builder, walk: &mut Walk, value: Value) -> Option<Value>
        requires {
            IsAtWork b.now self.old walk.old × IsWithin self.old.plan 1 × (value < length b.now.ops)
        }
        ensures {
            IsAtWork b.now self.new walk.new
            × AddsFew b.now self.old self.new walk.old walk.new 1
            × (walk.new.position ≡ walk.old.position)
        }
    {
        if let Some(new) = walk.renamed(b, &self.plan, value) {
            return Some(new);
        }
        let op = b.op(value);
        let new = walk.start + self.plan.ops.push(op);
        if walk.name(b, value, op) {
            Some(new)
        } else {
            None
        }
    }

    /// Writes the segment's test before it, and a label for those who know the answer.
    fn hoist(&mut self, b: &Builder, walk: &mut Walk, start: u32, label: Label, branch: u32)
        requires { CanSearch b.now self.old × (start < length b.now.ops) }
        ensures { CanSearch b.now self.new }
    {
        let offset = self.plan.ops.len();
        walk.begin(start, start + offset);
        while walk.position < branch.min(b.position()) && self.plan.has_room() {
            let op = b.at(walk.position);
            self.are_inside.put(walk.position + 1, true);
            if is_still(op) {
                walk.position += 1;
            } else if !self.repeat(b, walk, op) {
                return;
            }
        }
        if walk.position >= b.position() || !self.plan.has_room() {
            return;
        }
        if let Some(test) = self.copy(b, walk, b.at(walk.position)) {
            self.plan.ops.push(test);
        }
        let index = self.plan.ops.push(marker(Kind::Label, label, 0)) - offset;
        self.plan.land(label, start, index);
        self.plan.end_at(start, index + 1, offset, walk.position);
        self.are_dropped.put(walk.position, true);
    }
}

/// Whether a way gets from here to the end of the block, if it does so from the next position.
#[inline(always)]
fn is_clear_from(op: Op, is_clear: bool) -> bool {
    match op.kind {
        Kind::Label | Kind::Jump | Kind::Branch => true,
        Kind::Nothing | Kind::Constant | Kind::Frame | Kind::Set => is_clear,
        _ => is_clear && is_simple(op),
    }
}

/// Whether the operation itself says what the low byte is.
#[inline(always)]
fn is_known(b: &Builder, value: Value) -> bool
    requires { IsIndexed b.now × (value < length b.now.ops) }
{
    let op = b.at(value);
    let low = match op.kind {
        Kind::Insert if op.x == 0 => op.b,
        Kind::Insert => op.a,
        _ => value,
    };
    low != ANY && b.op(low).kind == Kind::Constant
}

fn is_taken(b: &Builder, walk: &Walk, op: Op) -> Option<bool>
    requires { IsIndexed b.now × HasNamed b.now op }
{
    if op.kind == Kind::Jump {
        Some(true)
    } else {
        walk.decided(b, op)
    }
}

/// What changes a variable or a scope has to stay before the segment.
#[inline(always)]
fn with_next(segment: Segment, walk: &Walk, op: Op) -> Segment
    ensures { (result.len ≡ segment.len) ⊎ (result.len ≡ walk.now.index) }
{
    if !is_simple(op) {
        Segment {
            start: NONE,
            ..segment
        }
    } else if segment.is_open && segment.start == NONE {
        Segment {
            is_open: true,
            start: walk.position,
            len: walk.index,
            latest: walk.latest,
        }
    } else {
        segment
    }
}
