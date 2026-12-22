// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes out the turns of a short loop whose count is known, for the next build to fold.
//!
//! Each turn is a copy of the body with labels of its own, and the loop moves below them.

ghost { from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed };
ghost {
  from Rattle.flat.specs.Passes.Peeling use IsInnermost, IsOutside, IsPrivate, aimed, moved, shift
};
ghost {
  from Rattle.flat.specs.Unrolling use
    CanAim, HasAllTurns, HasMoved, HasNamedLabels, HasRoomAfter, HasTurns, IsAfterTurns, IsWhole,
    MovesByTurns, Unrolls, fresh_after, in_turn
};
ghost { from Rattle.flat.specs.View use IsCounted, program_of };
ghost { from Rattle.flat_ir.specs.Program use IsShaped };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from Rattle.flat_rules.specs.Knowing use AreAvailable };
ghost { from Rattle.flat_stages.specs.Stages use Improves };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

mod count;

use crate::builder::{Builder, Target, UNAIMED};
use crate::improve::decide::third;
use crate::improve::prune::falls_through;
use crate::table::Table;
use flat_ir::*;
use limits::MAX_UNROLLING_MOVES;

/// A loop that only moves lanes often becomes one instruction.
const MORE_MOVES_FOR_LANES: u32 = 224;

#[derive(Drop)]
pub struct Unroller {
    ops: Table<Op>,
    /// The first turn's name for each label of the loop, and otherwise `NONE`.
    names: Table<Label>,
}

impl Unroller {
    pub fn new() -> Unroller {
        Unroller {
            ops: Table::new(),
            names: Table::new(),
        }
    }

    /// Says whether it has changed the function.
    pub fn run<level l>(&mut self, b: &mut Builder) -> bool
    where
        l >= 1,
        logic l
        requires shaped { IsShaped (program_of b.old) × IsCounted b.old × IsIndexed b.old }
        requires available { AreAvailable (program_of b.old) }
        ensures improves { Improves (program_of b.old) (program_of b.new) }
        ensures whole { IsWhole b.new }
    {
        b.forget_links();
        if b.latest_loop == 0 {
            return false;
        }
        let before = b.position();
        let mut budget = Budget::new(before);
        for label in 0..b.targets.len() {
            let turns = count::turns(b, label);
            let cost = turns as u64 * b.position() as u64;
            if 0 < turns && budget.pays(b, label, cost) {
                self.repeat(b, label, turns);
            }
        }
        b.position() != before
    }

    #[inline(never)]
    fn repeat(&mut self, b: &mut Builder, label: Label, turns: u32)
        requires { IsWhole b.old × (label < length b.old.targets) }
        ensures { Unrolls b.old b.new }
    {
        let start = b.targets.item(label).first;
        let Some(end) = end_of(b, label, start) else {
            return;
        };
        if !has_room(b, start, end, 0) {
            return;
        } else if !is_private(b, start, end) {
            return;
        }

        self.name_labels(b, start, end);
        let added = self.write(b, start, end, turns);
        if added == 0 {
            return;
        }
        let (size, len) = (b.position(), end - start + 1);
        std::mem::swap(&mut self.ops, &mut b.ops);
        move_by_turns(&mut b.targets, start, len, size, added);
        b.latest_loop = size + added;
    }

    fn name_labels(&mut self, b: &Builder, start: u32, end: u32)
        requires { IsWhole b.now × HasRoomAfter b.now start end 0 }
        ensures { HasNamedLabels b.now self.new.names start end }
    {
        let first = b.targets.len();
        self.names.fill(first, NONE);
        for position in start..end {
            let op = b.at(position);
            if binds(op) {
                self.names.put(op.c, first + (position - start));
            }
        }
    }

    /// Gives the number of operations that the turns add.
    fn write(&mut self, b: &Builder, start: u32, end: u32, turns: u32) -> u32
        requires {
            IsIndexed b.now
            × HasRoomAfter b.now start end 0
            × HasNamedLabels b.now self.old.names start end
        }
        ensures names { self.new.names ≡ self.old.names }
        ensures ops { HasAllTurns b.now self.new.names start end result self.new.ops }
    {
        self.ops.clear();
        for position in 0..start {
            self.ops.push(b.op(position));
        }
        let mut added = 0;
        for _turn in 0..turns {
            if !has_room(b, start, end, added) {
                break;
            }
            self.write_turn(b, start, end, added);
            added += end - start + 1;
        }
        for later in start..b.position() {
            self.ops.push(moved(b, b.at(later), start, added));
        }
        added
    }

    fn write_turn(&mut self, b: &Builder, start: u32, end: u32, added: u32)
        requires {
            (IsIndexed b.now × HasRoomAfter b.now start end added)
            × HasNamedLabels b.now self.old.names start end
            × HasTurns b.now self.old.names start end added self.old.ops
            × (length self.old.ops ≡ start + added)
        }
        ensures names { self.new.names ≡ self.old.names }
        ensures ops {
            HasTurns b.now self.new.names start end (added + (end - start + 1)) self.new.ops
            × (length self.new.ops ≡ end + 1 + added)
        }
    {
        for position in start..end + 1 {
            let op = in_turn(b, &self.names, start, end, added, position);
            self.ops.push(op);
        }
    }
}

/// What stands for the operation in the turn that begins `added` places further on.
#[inline(always)]
fn in_turn(b: &Builder, names: &Table<Label>, start: u32, end: u32, added: u32, position: u32) -> Op
    requires {
        (IsIndexed b.now × HasRoomAfter b.now start end added)
        × HasNamedLabels b.now names.now start end
        × (position ≤ end)
    }
    ensures { result ≡ in_turn b.now names.now start end added position }
{
    if position == start {
        NOTHING
    } else if position < end {
        aimed(names, added, moved(b, b.at(position), start, added))
    } else {
        marker(Kind::Label, b.targets.len() + added, 0)
    }
}

#[inline(always)]
fn aimed(names: &Table<Label>, added: u32, op: Op) -> Op
    requires { CanAim names.now added op }
    ensures { result ≡ aimed (fresh_after names.now added) op }
{
    if !matches!(op.kind, Kind::Label | Kind::Jump | Kind::Branch) {
        return op;
    }
    let name = names.item(op.c);
    let c = if name == NONE { op.c } else { name + added };
    Op { c, ..op }
}

#[inline(always)]
fn moved(_b: &Builder, op: Op, start: u32, len: u32) -> Op
    requires { HasNamed _b.now op × (length _b.now.ops + len < 2 ^ 32) }
    ensures { result ≡ moved start len op }
{
    let c = if has_third(op.kind) {
        shift(op.c, start, len)
    } else {
        op.c
    };
    Op {
        a: shift(op.a, start, len),
        b: shift(op.b, start, len),
        c,
        ..op
    }
}

#[inline(always)]
fn shift(position: u32, start: u32, len: u32) -> u32
    requires { position + len < 2 ^ 32 }
    ensures { result ≡ shift start len position }
{
    if position < start {
        position
    } else {
        position + len
    }
}

fn move_by_turns(targets: &mut Table<Target>, start: u32, len: u32, size: u32, added: u32)
    requires {
        (IsAfterTurns len added × (0 < len) × (start ≤ size))
        × (size + added < 2 ^ 31)
        × (length targets.old + added < 2 ^ 31)
    }
    ensures { MovesByTurns targets.old start len size added targets.new }
{
    let mut done = 0;
    while done < added {
        move_targets(targets, start + done, len, size + done);
        done += len;
    }
}

fn move_targets(targets: &mut Table<Target>, start: u32, len: u32, size: u32)
    requires { (size + len < 2 ^ 32) × (length targets.old + len < 2 ^ 32) }
    ensures { HasMoved targets.old targets.new start len size }
{
    let count = targets.len();
    for label in 0..count {
        let it = targets.item(label);
        if it.first < size {
            let first = shift(it.first, start, len);
            targets.put(label, Target { first, ..it });
        }
    }
    targets.grow(count + len, UNAIMED);
}

/// Where the loop ends, if it has none inside and no run falls out of it.
fn end_of(b: &Builder, label: Label, start: u32) -> Option<u32>
    requires { IsIndexed b.now }
    ensures {
        IfSome result λ end.
          IsInnermost (program_of b.now) label start end
          × ((start < end) × (end < length b.now.ops))
    }
{
    if start >= b.position() || !is_marker(b.op(start), Kind::Loop, label) {
        return None;
    }
    for position in start + 1..b.position() {
        let op = b.op(position);
        if is_loop_mark(op) {
            let is_closed = !falls_through(b.op(position - 1));
            return if is_closed && is_marker(op, Kind::EndLoop, label) {
                Some(position)
            } else {
                None
            };
        }
    }
    None
}

#[inline(always)]
fn is_loop_mark(op: Op) -> bool
    ensures { result ≡ false → ¬ (op.kind ≡ Kinds.Loop) × ¬ (op.kind ≡ Kinds.EndLoop) }
{
    matches!(op.kind, Kind::Loop | Kind::EndLoop)
}

#[inline(always)]
fn binds(op: Op) -> bool
    ensures does { IsTrue result → (op.kind ≡ Kinds.Label) ⊎ (op.kind ≡ Kinds.Loop) }
    ensures does_not { result ≡ false → ¬ (op.kind ≡ Kinds.Label) × ¬ (op.kind ≡ Kinds.Loop) }
{
    matches!(op.kind, Kind::Label | Kind::Loop)
}

#[inline(always)]
fn is_marker(op: Op, kind: Kind, label: Label) -> bool
    ensures { IsTrue result → (op.kind ≡ kind) × (op.c ≡ label) }
{
    op.kind == kind && op.c == label
}

fn has_room(b: &Builder, start: u32, end: u32, added: u32) -> bool
    requires { (start < end) × (end < length b.now.ops) }
    ensures { IsTrue result → HasRoomAfter b.now start end added }
{
    let len = added as u64 + (end - start) as u64 + 1;
    b.position() as u64 + len < 1 << 31 && b.targets.len() as u64 + len < 1 << 31
}

/// Whether nothing after the loop reads what it computes.
fn is_private(b: &Builder, start: u32, end: u32) -> bool
    requires { (end < length b.now.ops) × (length b.now.ops < 2 ^ 32) }
    ensures { IsTrue result → IsPrivate (program_of b.now) start end (length b.now.ops) }
{
    for position in end + 1..b.position() {
        let op = b.op(position);
        if is_inside(op.a, start, end)
            | is_inside(op.b, start, end)
            | is_inside(third(op), start, end)
        {
            return false;
        }
    }
    true
}

#[inline(always)]
fn is_inside(value: Value, start: u32, end: u32) -> bool
    ensures { result ≡ false → IsOutside start end value }
{
    start <= value && value <= end
}

#[derive(Clone, Copy)]
struct Budget {
    left: u64,
    /// For loops that only move lanes, once it is known that there are any.
    for_lanes: Option<u64>,
    size: u32,
}

impl Budget {
    fn new(size: u32) -> Budget {
        Budget {
            left: MAX_UNROLLING_MOVES * size as u64,
            for_lanes: None,
            size,
        }
    }

    fn pays(&mut self, b: &Builder, label: Label, cost: u64) -> bool
        requires { label < length b.now.targets }
    {
        if cost <= self.left {
            self.left -= cost;
            return true;
        }
        let more = match self.for_lanes {
            Some(more) => more,
            None => moves_for_lanes(b) as u64 * self.size as u64,
        };
        let pays = cost <= more && only_moves(b, b.targets.item(label).first);
        self.for_lanes = Some(if pays { more - cost } else { more });
        pays
    }
}

fn moves_for_lanes(b: &Builder) -> u32 {
    for op in b.ops.as_slice() {
        if matches!(op.kind, Kind::GetLane) {
            return MORE_MOVES_FOR_LANES;
        }
    }
    0
}

/// Whether the loop computes nothing but places.
fn only_moves(b: &Builder, start: u32) -> bool {
    for position in start..b.position() {
        let op = b.ops.item_if_any(position, NOTHING);
        match op.kind {
            Kind::EndLoop => return true,
            Kind::Alu if op.x != ADD && op.x != SUB => return false,
            Kind::Multiply | Kind::Divide | Kind::Rotate | Kind::Count => return false,
            Kind::FloatBinary | Kind::Lanes => return false,
            Kind::Call if op.x != FOR_GOOD => return false,
            _ => {}
        }
    }
    false
}
