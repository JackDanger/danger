// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Follows the old program from a position on, beside the new operations that stand for it.

ghost { from Rattle.flat.specs.Dispatching use CanCheck };
ghost { from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed };
ghost {
  from Rattle.flat.specs.Passes.Bypassing use
    Decides, IsConstant, IsWord, Knows, cell, is_simple, is_still, unknown, verdict
};
ghost {
  from Rattle.flat.specs.Threading use
    CanTake, Copies, CopiesAs, Hops, IsRenamed, Names, Skips, StaysOn, Takes, holding_of
};
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Program use is_label, op_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.Option use some };

use super::cells::{Cell, Held, Known, UNKNOWN};
use super::lives::Lives;
use crate::builder::Builder;
use crate::dispatch::Plan;
use crate::improve::decide::bits_of;
use crate::improve::is_same;
use crate::table::Table;
use flat_ir::*;

#[derive(Drop)]
pub struct Walk {
    pub start: u32,
    /// Where the first new operation goes.
    pub base: u32,
    pub position: u32,
    /// How many new operations are behind.
    pub index: u32,
    pub cells: Table<Cell>,
    pub held: Table<Held>,
    /// The last read of a value that was computed on the way, or `NONE` if there is no telling.
    pub latest: u32,
}

impl Walk {
    pub fn new() -> Walk {
        Walk {
            start: 0,
            base: 0,
            position: 0,
            index: 0,
            cells: Table::new(),
            held: Table::new(),
            latest: 0,
        }
    }

    /// What variables are known to hold is kept.
    pub fn begin(&mut self, start: u32, base: u32)
        ensures {
            self.new ≡ record {
              start = start;
              base = base;
              position = start;
              index = 0;
              cells = [];
              held = self.old.held;
              latest = 0;
            }
        }
    {
        (self.start, self.base, self.position) = (start, base, start);
        (self.index, self.latest) = (0, 0);
        self.cells.clear();
    }

    fn known(&self, b: &Builder, value: Value) -> Known
        requires { IsIndexed b.now × (value < length b.now.ops) }
        ensures { Knows (program_of b.now) self.now.cells value result }
    {
        let op = b.at(value);
        if op.kind != Kind::Extend || op.x != 0 {
            return self.known_at_once(b, value);
        }
        let source = self.known_at_once(b, op.a);
        if source.bytes < op.width || op.width > 8 {
            return UNKNOWN;
        }
        Known {
            bytes: 8,
            bits: extended(source.bits, op.width, false),
        }
    }

    fn known_at_once(&self, b: &Builder, value: Value) -> Known
        requires { IsIndexed b.now × (value < length b.now.ops) }
        ensures { Knows (program_of b.now) self.now.cells value result }
    {
        let op = b.at(value);
        if is_constant(b, value) {
            Known {
                bytes: 8,
                bits: bits_of(op),
            }
        } else if op.kind != Kind::Insert {
            self.noted(b, value)
        } else if op.x > 0 && is_constant(b, op.a) {
            Known {
                bytes: op.x,
                bits: bits_of(b.op(op.a)),
            }
        } else if op.x == 0 && is_constant(b, op.b) {
            Known {
                bytes: op.width,
                bits: bits_of(b.op(op.b)),
            }
        } else {
            UNKNOWN
        }
    }

    fn noted(&self, _b: &Builder, value: Value) -> Known
        ensures { Knows (program_of _b.now) self.now.cells value result }
    {
        for index in 0..self.cells.len() {
            let cell = self.cells.item(index);
            if cell.old == value {
                return cell.known;
            }
        }
        UNKNOWN
    }

    fn held_by(&self, variable: Variable) -> Known
        ensures { result ≡ holding_of self.now.held variable }
    {
        let mut count = self.held.len();
        while count > 0 {
            let held = self.held.item(count - 1);
            if held.variable == variable {
                return held.known;
            }
            count -= 1;
        }
        UNKNOWN
    }

    /// Whether the branch is taken, if that is known.
    pub fn decided(&self, b: &Builder, op: Op) -> Option<bool>
        requires { IsIndexed b.now × HasNamed b.now op }
        ensures { IfSome result (Decides (program_of b.now) self.now.cells op) }
    {
        if op.kind != Kind::Branch || op.width > 8 || !is_word(b, op.a) || !is_word(b, op.b) {
            return None;
        }
        let (left, right) = (self.known(b, op.a), self.known(b, op.b));
        if left.bytes < op.width || right.bytes < op.width {
            return None;
        }
        verdict(
            op.x,
            left.bits & mask(op.width),
            right.bits & mask(op.width),
        )
    }

    /// Passes an operation that changes nothing, or a jump whose end is known.
    pub fn skip(&mut self, b: &Builder, plan: &Plan) -> bool
        requires { CanCheck b.now plan.now × (self.old.position < length b.now.ops) }
        ensures { Skips b.now plan.now self.old self.new result }
    {
        let op = b.at(self.position);
        if self.position <= self.start {
            return false;
        } else if is_idle(op) {
            self.position += 1;
            return true;
        } else if op.kind == Kind::Jump {
            return self.hop(b, plan, op.c);
        }
        match self.decided(b, op) {
            Some(true) => self.hop(b, plan, op.c),
            Some(false) => {
                self.position += 1;
                true
            }
            None => false,
        }
    }

    fn hop(&mut self, b: &Builder, plan: &Plan, label: Label) -> bool
        requires { CanCheck b.now plan.now × (label < length b.now.targets) }
        ensures { Hops b.now self.old self.new label result }
    {
        let Some(to) = place_after(b, plan, label, self.position) else {
            return false;
        };
        self.position = to;
        true
    }

    /// Passes a new operation, and the old one that it is a copy of.
    pub fn take(&mut self, b: &Builder, plan: &Plan, lives: &Lives, new: Op) -> bool
        requires { CanTake b.now plan.now lives.now self.old }
        ensures stays { StaysOn self.old self.new }
        ensures takes { IsTrue result → Takes b.now plan.now lives.now self.old self.new new }
    {
        let op = b.at(self.position);
        if is_still(new) {
            let source = if is_same(new, b.op(op.a)) { op.a } else { op.b };
            self.name(b, source, new)
        } else if op.kind == Kind::Frame {
            self.open(op, new)
        } else if op.kind == Kind::Set {
            self.set(b, plan, op, new)
        } else {
            self.copy(b, plan, lives, new)
        }
    }

    /// A constant or a place in the frame is written again.
    pub fn name(&mut self, b: &Builder, source: Value, new: Op) -> bool
        requires { (source < length b.now.ops) × (self.old.base + self.old.index + 1 < 2 ^ 32) }
        ensures stays { StaysOn self.old self.new × (self.new.position ≡ self.old.position) }
        ensures names { IsTrue result → Names b.now self.old self.new source new }
    {
        let op = b.op(source);
        if source == ANY || op.kind == Kind::Nothing || !is_still(op) || !is_same(new, op) {
            return false;
        }
        self.note(source, UNKNOWN);
        true
    }

    fn open(&mut self, op: Op, new: Op) -> bool
        requires { (self.old.position < 2 ^ 31) × (self.old.base + self.old.index + 1 < 2 ^ 32) }
        ensures stays { StaysOn self.old self.new }
        ensures opens {
            IsTrue result
            → ((self.old.start < self.old.position) × (new ≡ op))
              × (self.new ≡ record self.old {
                position = self.old.position + 1;
                index = self.old.index + 1;
                cells =
                    self.old.cells
                    ++ [ cell self.old.position (self.old.base + self.old.index) unknown ];
              })
        }
    {
        if self.position <= self.start || !is_same(new, op) {
            return false;
        }
        self.note(self.position, UNKNOWN);
        self.position += 1;
        true
    }

    fn set(&mut self, b: &Builder, plan: &Plan, op: Op, new: Op) -> bool
        requires {
            CanCheck b.now plan.now
            × HasNamed b.now op
            × (self.old.position < 2 ^ 31)
            × (self.old.base + self.old.index + 1 < 2 ^ 32)
        }
        ensures stays { StaysOn self.old self.new }
        ensures sets {
            IsTrue result
            → CopiesAs plan.now self.old op new
              × (known : _) × Knows (program_of b.now) self.old.cells op.a known
              × (self.new ≡ record self.old {
                position = self.old.position + 1;
                index = self.old.index + 1;
                held = self.old.held ++ [ record { variable = op.c; known = known } ];
              })
        }
    {
        if !self.is_copy(b, plan, op, new) {
            return false;
        }
        self.hold(op.c, self.known(b, op.a));
        self.index += 1;
        self.position += 1;
        true
    }

    pub fn copy(&mut self, b: &Builder, plan: &Plan, lives: &Lives, new: Op) -> bool
        requires { CanTake b.now plan.now lives.now self.old }
        ensures stays { StaysOn self.old self.new }
        ensures copies { IsTrue result → Copies b.now plan.now lives.now self.old self.new new }
    {
        let op = b.at(self.position);
        if self.position == ANY || !is_simple(op) || !self.is_copy(b, plan, op, new) {
            return false;
        }
        self.note(self.position, self.result(op));
        self.latest = later(self.latest, lives.last(b, self.position));
        self.position += 1;
        true
    }

    fn result(&self, op: Op) -> Known
        ensures {
            (result ≡ unknown) ⊎ (op.kind ≡ Kinds.Get) × (result ≡ holding_of self.now.held op.c)
        }
    {
        if op.kind == Kind::Get {
            self.held_by(op.c)
        } else {
            UNKNOWN
        }
    }

    #[inline(always)]
    fn note(&mut self, old: Value, known: Known)
        requires { self.old.base + self.old.index + 1 < 2 ^ 32 }
        ensures {
            self.new ≡ record self.old {
              index = self.old.index + 1;
              cells = self.old.cells ++ [ cell old (self.old.base + self.old.index) known ];
            }
        }
    {
        let new = self.base + self.index;
        self.cells.push(Cell { old, new, known });
        self.index += 1;
    }

    #[inline(always)]
    fn hold(&mut self, variable: Variable, known: Known)
        ensures {
            self.new ≡ record self.old {
              held = self.old.held ++ [ record { variable = variable; known = known } ];
            }
        }
    {
        self.held.push(Held { variable, known });
    }

    pub fn is_copy(&self, _b: &Builder, plan: &Plan, op: Op, new: Op) -> bool
        requires { CanCheck _b.now plan.now × HasNamed _b.now op }
        ensures { IsTrue result → CopiesAs plan.now self.now op new }
    {
        let (a, b) = (new.a, new.b);
        is_same(new, Op { a, b, ..op })
            && self.renamed(_b, plan, op.a) == Some(a)
            && self.renamed(_b, plan, op.b) == Some(b)
    }

    /// The value's name among the new operations.
    pub fn renamed(&self, _b: &Builder, plan: &Plan, value: Value) -> Option<Value>
        requires { CanCheck _b.now plan.now × (value < length _b.now.ops) }
        ensures { IfSome result (IsRenamed plan.now self.now value) }
    {
        if value < self.start {
            return Some(plan.shifted(value));
        }
        for index in 0..self.cells.len() {
            let cell = self.cells.item(index);
            if cell.old == value {
                return Some(cell.new);
            }
        }
        None
    }
}

/// Where the label is, if that is ahead.
pub fn place_after(b: &Builder, plan: &Plan, label: Label, position: u32) -> Option<u32>
    requires { CanCheck b.now plan.now × (label < length b.now.targets) }
    ensures {
        IfSome result λ to.
          ((position < to) × (to < length b.now.ops))
          × (is_label label (op_at (program_of b.now) to) ≡ true)
    }
{
    let to = plan.places.item(label);
    if to <= position || to >= b.position() {
        return None;
    }
    let op = b.op(to);
    if op.kind == Kind::Label && op.c == label {
        Some(to)
    } else {
        None
    }
}

#[inline(always)]
pub fn later(latest: u32, last: u32) -> u32
    ensures { (latest ≤ result) × (result < 2 ^ 32 - 1 → (0 < last) × (last ≤ result)) }
{
    if last == 0 { NONE } else { latest.max(last) }
}

fn verdict(condition: u8, left: u64, right: u64) -> Option<bool>
    ensures { IfSome result λ it. verdict condition left right ≡ some it }
{
    match condition {
        EQUAL => Some(left == right),
        NOT_EQUAL => Some(left != right),
        BELOW => Some(left < right),
        ABOVE_OR_EQUAL => Some(right <= left),
        _ => None,
    }
}

#[inline(always)]
fn is_word(b: &Builder, value: Value) -> bool
    requires { value < length b.now.ops }
    ensures { IsTrue result → IsWord (program_of b.now) value }
{
    value != ANY && b.op(value).class <= 8
}

#[inline(always)]
fn is_constant(b: &Builder, value: Value) -> bool
    requires { value < length b.now.ops }
    ensures { IsTrue result → IsConstant (program_of b.now) value }
{
    is_word(b, value) && b.op(value).kind == Kind::Constant
}

#[inline(always)]
pub fn is_still(op: Op) -> bool
    ensures { result ≡ is_still op }
{
    match op.kind {
        Kind::Nothing | Kind::Constant => true,
        Kind::Frame => op.x == 0,
        _ => false,
    }
}

#[inline(always)]
fn is_idle(op: Op) -> bool
    ensures { IsTrue result → (is_still op ≡ true) ⊎ (op.kind ≡ Kinds.Label) }
{
    is_still(op) || op.kind == Kind::Label
}

/// It gives a word from values and variables alone, and is cheap to repeat.
#[inline(always)]
pub fn is_simple(op: Op) -> bool
    ensures { result ≡ is_simple op }
{
    match op.kind {
        Kind::Get | Kind::Symbol | Kind::Address | Kind::Alu => op.class <= 8,
        Kind::Shift | Kind::Extend | Kind::Insert | Kind::Compare => op.class <= 8,
        _ => false,
    }
}
