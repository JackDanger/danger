// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looks for branches that only pick the value of a variable, and writes conditional moves for
//! them. `picks/check.rt` has the last word.

ghost { from Rattle.flat.specs.Dispatching use CanCheck, IsWithin, WritesFew };
ghost { from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed };
ghost { from Rattle.flat.specs.Passes.Picking use is_whole };
ghost { from Rattle.flat.specs.Picking use CanPick, IsSpan, JumpsInside, OnlyAdds };
ghost { from Rattle.flat.specs.Threading use AreFound };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Program use kind_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

pub mod check;

use super::lives::Lives;
use super::walk::{later, place_after};
use crate::builder::Builder;
use crate::dispatch::Plan;
use crate::fold;
use crate::fold::selects::with_test;
use crate::table::Table;
use check::{is_copied, is_shown};
use flat_ir::*;
use limits::{MAX_PICK_COPIES, MAX_PICK_STEPS, MAX_PICK_TESTS};

/// What stands for an old operation.
#[derive(Clone, Copy)]
pub struct Note {
    /// The new value for its own.
    pub twin: Value,
    /// The new value that a run from here gives the variable, or zero once it has.
    pub aim: Value,
    /// The old name of that, if it has one.
    source: Value,
}

const UNSET: Note = Note {
    twin: ANY,
    aim: NONE,
    source: ANY,
};

/// The `source` of a label that a jump has gone to, until its aim is known.
const AIMED: Value = NONE;

/// The operations from the first branch up to `end`, which lead to the label `out`.
#[derive(Clone, Copy)]
pub struct Span {
    pub start: u32,
    pub end: u32,
    pub variable: Variable,
    pub out: Label,
}

/// How far the walk over a span has come.
#[derive(Clone, Copy)]
struct Progress {
    is_set: bool,
    is_reached: bool,
    /// The last label inside that a jump goes to.
    reach: u32,
    /// Where the latest operation jumps to inside, or `NONE`.
    to: u32,
    tests: u32,
    copies: u32,
    /// The last read of a value that the span computes.
    latest: u32,
}

/// What follows a position, as far as a branch there may only pick a value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ahead {
    Other,
    /// A jump or a label.
    Join,
    /// A `Set` and a jump or a label, after little else.
    LastSet,
}

impl Ahead {
    #[inline(always)]
    pub fn before(self, kind: Kind) -> Ahead {
        match kind {
            Kind::Nothing | Kind::Constant => self,
            Kind::Set if self == Ahead::Join => Ahead::LastSet,
            Kind::Jump | Kind::Label => Ahead::Join,
            _ if self != Ahead::LastSet => Ahead::Other,
            _ if kind == Kind::Branch || is_copied(kind) => self,
            _ => Ahead::Other,
        }
    }
}

#[derive(Drop)]
pub struct Picks {
    /// By position. Only those of spans count.
    pub notes: Table<Note>,
    /// The old names of each new operation's operands, where they have some.
    pub sources: Table<[Value; 3]>,
}

impl Picks {
    pub fn new() -> Picks {
        Picks {
            notes: Table::new(),
            sources: Table::new(),
        }
    }

    pub fn begin(&mut self, b: &Builder)
        ensures { length b.now.ops ≤ length self.new.notes }
    {
        self.notes.grow(b.position(), UNSET);
    }

    /// Gives the end of the span that it replaced, or zero. `set` is where the first `Set` is.
    pub fn pick(&mut self, b: &Builder, plan: &mut Plan, lives: &Lives, start: u32, set: u32) -> u32
        requires {
            CanPick b.now plan.old self.old 0
            × AreFound b.now lives.now
            × ((start < length b.now.ops) × (set < length b.now.ops))
        }
        ensures { OnlyAdds b.now plan.old plan.new self.new 8 }
    {
        let Some(span) = span_from(b, start, set) else {
            return 0;
        };
        let end = self.replace(b, plan, lives, span);
        if end > 0 || !plan.has_room() {
            return end;
        }
        match label_after(b, plan, span) {
            Some(out) => self.replace(b, plan, lives, Span { out, ..span }),
            None => 0,
        }
    }

    fn replace(&mut self, b: &Builder, plan: &mut Plan, lives: &Lives, span: Span) -> u32
        requires {
            CanPick b.now plan.old self.old 0 × AreFound b.now lives.now × IsSpan b.now span
        }
        ensures { OnlyAdds b.now plan.old plan.new self.new 8 }
    {
        let (start, offset) = (span.start, plan.ops.len());
        // Something has to come before the choice.
        self.add(plan, start, marker(Kind::Constant, 0, 0), [ANY; 3]);
        let end = self.copy_all(b, plan, lives, span);
        if end == 0 || !self.choose_all(b, plan, Span { end, ..span }) || !plan.has_room() {
            plan.ops.truncate(offset);
            return 0;
        }
        let chosen = self.notes.item(start).aim;
        plan.ops.push(Op {
            a: chosen,
            ..marker(Kind::Set, span.variable, 0)
        });
        let last = plan.ops.push(marker(Kind::Jump, span.out, 0));
        plan.end_at(start, last + 1 - offset, offset, end);
        end
    }

    fn add(&mut self, plan: &mut Plan, start: u32, op: Op, sources: [Value; 3]) -> Value
        requires { IsWithin plan.old 4 × (start < 2 ^ 31) }
        ensures writes { WritesFew plan.old plan.new 1 × (self.new.notes ≡ self.old.notes) }
        ensures same { plan.new.landings ≡ plan.old.landings }
    {
        let index = plan.ops.push(op);
        self.sources.grow(index + 1, sources);
        self.sources.put(index, sources);
        start + index
    }

    fn renamed(&self, b: &Builder, plan: &Plan, start: u32, value: Value) -> Value
        requires { CanPick b.now plan.now self.now 8 × (value < length b.now.ops) }
    {
        if value < start {
            plan.shifted(value)
        } else {
            self.notes.item(value).twin
        }
    }

    /// Copies what the arms compute, and gives the end of the span, or zero.
    fn copy_all(&mut self, b: &Builder, plan: &mut Plan, lives: &Lives, span: Span) -> u32
        requires {
            CanPick b.now plan.old self.old 1 × AreFound b.now lives.now × IsSpan b.now span
        }
        ensures adds { OnlyAdds b.now plan.old plan.new self.new 8 }
        ensures ends { (result ≡ 0) ⊎ (span.start < result) × (result < length b.now.ops) }
    {
        let mut progress = Progress {
            is_set: false,
            is_reached: true,
            reach: span.start,
            to: NONE,
            tests: 0,
            copies: 0,
            latest: 0,
        };
        let limit = (b.position() - 1).min(span.start + MAX_PICK_STEPS);
        for position in span.start..limit {
            self.notes.put(position, UNSET);
        }
        for position in span.start..limit {
            let op = b.at(position);
            if op.kind == Kind::Label && op.c == span.out {
                return ending(progress, span.start, position);
            } else if !plan.has_room() {
                return 0;
            }
            let Some(next) = self.copy(b, plan, lives, span, position, progress) else {
                return 0;
            };
            progress = next;
            if op.kind == Kind::Jump && progress.reach <= position {
                return ending(progress, span.start, position + 1);
            }
        }
        0
    }

    fn copy(
        &mut self,
        b: &Builder,
        plan: &mut Plan,
        lives: &Lives,
        span: Span,
        position: u32,
        progress: Progress,
    ) -> Option<Progress>
        requires {
            (CanPick b.now plan.old self.old 0 × AreFound b.now lives.now)
            × IsSpan b.now span
            × ((position < length b.now.ops) × (progress.to ≡ 2 ^ 32 - 1))
        }
        ensures adds { OnlyAdds b.now plan.old plan.new self.new 8 }
        ensures next { IfSome result λ it. it.to ≡ 2 ^ 32 - 1 }
    {
        let op = b.at(position);
        let progress = if op.kind == Kind::Label {
            joined(progress, self.notes.item(position))?
        } else {
            progress
        };
        let next = advanced(b, plan, lives, span, position, progress)?;
        let aim = if progress.is_set { 0 } else { NONE };
        if next.to != NONE && !self.agrees(next.to, aim) {
            return None;
        }
        let twin = self.twin(b, plan, span.start, op);
        self.notes.put(position, Note { twin, aim, ..UNSET });
        Some(Progress { to: NONE, ..next })
    }

    /// All jumps to a label have set the variable, or none has.
    fn agrees(&mut self, label_at: u32, aim: Value) -> bool
        requires { label_at < length self.old.notes }
        ensures { length self.new.notes ≡ length self.old.notes }
    {
        let (old, source) = (self.notes.item(label_at), AIMED);
        self.notes.put(label_at, Note { aim, source, ..old });
        old.source != AIMED || old.aim == aim
    }

    fn twin(&mut self, b: &Builder, plan: &mut Plan, start: u32, op: Op) -> Value
        requires { CanPick b.now plan.old self.old 0 × HasNamed b.now op × (start < 2 ^ 31) }
        ensures { OnlyAdds b.now plan.old plan.new self.new 8 }
    {
        if op.kind == Kind::Constant {
            return self.add(plan, start, op, [ANY; 3]);
        } else if !is_copied(op.kind) {
            return ANY;
        }
        let copy = Op {
            a: self.renamed(b, plan, start, op.a),
            b: self.renamed(b, plan, start, op.b),
            class: if op.kind == Kind::Compare { 1 } else { 8 },
            ..op
        };
        self.add(plan, start, copy, [op.a, op.b, ANY])
    }

    /// Goes back over the span, so that the first branch's choice comes last.
    fn choose_all(&mut self, b: &Builder, plan: &mut Plan, span: Span) -> bool
        requires {
            CanPick b.now plan.old self.old 8
            × IsSpan b.now span
            × ((span.start < span.end) × (span.end < length b.now.ops))
        }
        ensures { OnlyAdds b.now plan.old plan.new self.new 8 }
    {
        let mut next = UNSET;
        for back in 0..span.end - span.start {
            let position = span.end - 1 - back;
            let note = self.notes.item(position);
            if !plan.has_room() {
                return false;
            } else if note.aim == 0 {
                next = note;
            } else {
                let Some(own) = self.choose(b, plan, span, position, next) else {
                    return false;
                };
                next = Note {
                    twin: note.twin,
                    ..own
                };
                self.notes.put(position, next);
            }
        }
        true
    }

    /// What a run from here picks, if one from the next position picks `next`.
    fn choose(
        &mut self,
        b: &Builder,
        plan: &mut Plan,
        span: Span,
        position: u32,
        next: Note,
    ) -> Option<Note>
        requires {
            CanPick b.now plan.old self.old 0 × IsSpan b.now span × (position < length b.now.ops)
        }
        ensures { OnlyAdds b.now plan.old plan.new self.new 8 }
    {
        let op = b.at(position);
        match op.kind {
            Kind::Set => Some(Note {
                aim: self.renamed(b, plan, span.start, op.a),
                source: op.a,
                ..UNSET
            }),
            Kind::Jump => Some(self.at_label(b, plan, span, op.c)),
            Kind::Branch => {
                let if_set = self.or_kept(plan, span, next);
                let otherwise = self.at_label(b, plan, span, op.c);
                self.select(b, plan, span, position, if_set, otherwise)
            }
            _ => Some(self.or_kept(plan, span, next)),
        }
    }

    fn at_label(&mut self, b: &Builder, plan: &mut Plan, span: Span, label: Label) -> Note
        requires {
            CanPick b.now plan.old self.old 1 × IsSpan b.now span × (label < length b.now.targets)
        }
        ensures writes { WritesFew plan.old plan.new 1 × (self.new.notes ≡ self.old.notes) }
        ensures same { plan.new.landings ≡ plan.old.landings }
    {
        match place_after(b, plan, label, span.start) {
            Some(to) if label != span.out => self.notes.item(to),
            _ => self.or_kept(plan, span, UNSET),
        }
    }

    /// A run that leaves without setting the variable picks what it holds.
    fn or_kept(&mut self, plan: &mut Plan, span: Span, note: Note) -> Note
        requires { IsWithin plan.old 1 × (span.start < 2 ^ 31) }
        ensures writes { WritesFew plan.old plan.new 1 × (self.new.notes ≡ self.old.notes) }
        ensures same { plan.new.landings ≡ plan.old.landings }
    {
        if note.aim != NONE {
            return note;
        }
        let get = marker(Kind::Get, span.variable, 0);
        Note {
            aim: self.add(plan, span.start, get, [ANY; 3]),
            ..UNSET
        }
    }

    /// Only the first branch's choice may name a value that another way leaves out.
    fn select(
        &mut self,
        b: &Builder,
        plan: &mut Plan,
        span: Span,
        position: u32,
        if_set: Note,
        otherwise: Note,
    ) -> Option<Note>
        requires {
            CanPick b.now plan.old self.old 2 × IsSpan b.now span × (position < length b.now.ops)
        }
        ensures { OnlyAdds b.now plan.old plan.new self.new 8 }
    {
        let (test, start) = (b.at(position), span.start);
        let both_exist = exists(b, start, if_set.source) && exists(b, start, otherwise.source);
        if !can_compare(b, start, test) || position != start && !both_exist {
            return None;
        }
        let compare = Op {
            kind: Kind::Compare,
            x: test.x ^ 1,
            class: 1,
            a: self.renamed(b, plan, start, test.a),
            b: self.renamed(b, plan, start, test.b),
            c: 0,
            ..test
        };
        let select = op(Kind::Select, 8, 0, 8, if_set.aim, otherwise.aim);
        let (select, third) = match with_test(select, compare, fold::bits(b, test.b)) {
            Some(own) if own.c == compare.a => (own, test.a),
            Some(own) => (own, test.b),
            None => {
                let c = self.add(plan, start, compare, [test.a, test.b, ANY]);
                (Op { c, ..select }, ANY)
            }
        };
        Some(Note {
            aim: self.add(
                plan,
                start,
                select,
                [if_set.source, otherwise.source, third],
            ),
            ..UNSET
        })
    }
}

/// The first `Set` after a branch, if little comes between them.
pub fn first_set(b: &Builder, start: u32) -> Option<u32>
    requires { IsIndexed b.now × (start < length b.now.ops) × (length b.now.ops < 2 ^ 31) }
    ensures { IfSome result λ it. it < length b.now.ops }
{
    for position in start + 1..b.position().min(start + MAX_PICK_STEPS) {
        match b.op(position).kind {
            Kind::Set => return Some(position),
            kind if comes_before_set(kind) => {}
            _ => return None,
        }
    }
    None
}

#[inline(always)]
fn comes_before_set(kind: Kind) -> bool {
    match kind {
        Kind::Nothing | Kind::Constant | Kind::Label | Kind::Jump | Kind::Branch => true,
        _ => is_copied(kind),
    }
}

/// Whether any branch passes the quick tests.
pub fn has_candidate(b: &Builder) -> bool
    requires { IsIndexed b.now × (length b.now.ops < 2 ^ 31) }
{
    for position in 0..b.position() {
        if b.op(position).kind == Kind::Branch && is_candidate(b, position) {
            return true;
        }
    }
    false
}

#[inline(never)]
fn is_candidate(b: &Builder, start: u32) -> bool
    requires { IsIndexed b.now × (start < length b.now.ops) × (length b.now.ops < 2 ^ 31) }
{
    match first_set(b, start) {
        Some(set) => span_from(b, start, set).is_some(),
        None => false,
    }
}

/// The arm that follows the jump, if the branch goes there, does more than a span may.
fn has_long_arm(b: &Builder, branch: Op, jump: u32, variable: Variable) -> bool
    requires { (jump < length b.now.ops) × (length b.now.ops < 2 ^ 31) }
{
    let mut is_inside = false;
    for position in jump + 1..b.position().min(jump + MAX_PICK_STEPS) {
        let op = b.op(position);
        match op.kind {
            Kind::Label if !is_inside && op.c == branch.c => is_inside = true,
            Kind::Label | Kind::Jump | Kind::Branch => return false,
            Kind::Set => return is_inside && op.c != variable,
            kind if comes_before_set(kind) => {}
            _ => return is_inside,
        }
    }
    false
}

/// The label that follows the `Set` is where the ways meet.
fn span_from(b: &Builder, start: u32, set: u32) -> Option<Span>
    requires {
        IsIndexed b.now
        × ((start < length b.now.ops) × (set < length b.now.ops))
        × (length b.now.ops < 2 ^ 31)
    }
    ensures { IfSome result λ it. IsSpan b.now it × (it.start ≡ start) }
{
    let first = b.at(set);
    if first.kind != Kind::Set {
        return None;
    }
    let known = b.variables.item(first.c);
    let (branch, at) = (b.at(start), next_join(b, set)?);
    let join = b.at(at);
    if known.is_float || known.number >= b.read_count || !can_compare(b, start, branch) {
        return None;
    } else if join.kind == Kind::Jump
        && join.c != branch.c
        && has_long_arm(b, branch, at, first.c)
    {
        return None;
    }
    Some(Span {
        start,
        end: 0,
        variable: first.c,
        out: join.c,
    })
}

/// The jump or the label that comes next, if nothing is done before it.
fn next_join(b: &Builder, after: u32) -> Option<u32>
    requires { (after < length b.now.ops) × (length b.now.ops < 2 ^ 31) }
    ensures {
        IfSome result λ it.
          (it < length b.now.ops)
          × ((kind_at (program_of b.now) it ≡ Kinds.Jump)
              ⊎ (kind_at (program_of b.now) it ≡ Kinds.Label))
    }
{
    for position in after + 1..b.position().min(after + MAX_PICK_STEPS) {
        match b.op(position).kind {
            Kind::Nothing | Kind::Constant => {}
            Kind::Jump | Kind::Label => return Some(position),
            _ => return None,
        }
    }
    None
}

/// Where a run goes on to from the span's label, if it does nothing there.
fn label_after(b: &Builder, plan: &Plan, span: Span) -> Option<Label>
    requires { CanCheck b.now plan.now × IsSpan b.now span }
    ensures { IfSome result λ it. it < length b.now.targets }
{
    let place = place_after(b, plan, span.out, span.start)?;
    Some(b.at(next_join(b, place)?).c)
}

/// Nothing past the end is part of the span, or reads its values.
fn ending(progress: Progress, start: u32, end: u32) -> u32
    ensures { (result ≡ 0) ⊎ (start < result) × (result ≡ end) }
{
    if start < end && progress.reach < end && progress.latest < end {
        end
    } else {
        0
    }
}

/// Those who fall into a label agree with those who jump to it.
fn joined(progress: Progress, label: Note) -> Option<Progress>
    ensures { IfSome result λ it. it.to ≡ progress.to }
{
    let is_set = if label.source == AIMED {
        label.aim == 0
    } else {
        progress.is_set
    };
    if progress.is_reached && progress.is_set != is_set {
        return None;
    }
    Some(Progress {
        is_set,
        is_reached: true,
        ..progress
    })
}

/// `None` if the operation can't be part of the span.
fn advanced(
    b: &Builder,
    plan: &Plan,
    lives: &Lives,
    span: Span,
    position: u32,
    progress: Progress,
) -> Option<Progress>
    requires {
        (CanCheck b.now plan.now × AreFound b.now lives.now)
        × IsSpan b.now span
        × ((position < length b.now.ops) × (progress.to ≡ 2 ^ 32 - 1))
    }
    ensures { IfSome result (JumpsInside b.now) }
{
    let op = b.at(position);
    match op.kind {
        Kind::Nothing | Kind::Constant | Kind::Label => Some(progress),
        Kind::Jump => Some(Progress {
            is_set: false,
            is_reached: false,
            ..aimed(b, plan, span, position, progress)?
        }),
        _ if progress.is_set => None,
        Kind::Branch if progress.tests < MAX_PICK_TESTS => Some(Progress {
            tests: progress.tests + 1,
            ..aimed(b, plan, span, position, progress)?
        }),
        Kind::Set if op.c == span.variable && op.a != ANY => Some(Progress {
            is_set: true,
            ..progress
        }),
        _ if position > 0 && has_room(progress, op) && is_safe(b, span.start, op) => {
            Some(Progress {
                copies: progress.copies + cost(op),
                latest: later(progress.latest, lives.last(b, position)),
                ..progress
            })
        }
        _ => None,
    }
}

#[inline(always)]
fn has_room(progress: Progress, op: Op) -> bool
    ensures { IsTrue result → progress.copies < 2 ^ 16 }
{
    progress.copies < MAX_PICK_COPIES && progress.copies + cost(op) <= MAX_PICK_COPIES
}

/// A product takes three times as long as a sum.
#[inline(always)]
fn cost(op: Op) -> u32
    ensures { result ≤ 3 }
{
    if op.kind == Kind::Multiply { 3 } else { 1 }
}

/// A jump leaves, or goes on inside.
fn aimed(
    b: &Builder,
    plan: &Plan,
    span: Span,
    position: u32,
    progress: Progress,
) -> Option<Progress>
    requires {
        CanCheck b.now plan.now × (position < length b.now.ops) × JumpsInside b.now progress
    }
    ensures { IfSome result (JumpsInside b.now) }
{
    let op = b.at(position);
    if !matches!(op.kind, Kind::Jump | Kind::Branch) {
        None
    } else if op.c == span.out {
        Some(progress)
    } else {
        let to = place_after(b, plan, op.c, position)?;
        Some(Progress {
            reach: progress.reach.max(to),
            to,
            ..progress
        })
    }
}

fn is_safe(b: &Builder, start: u32, op: Op) -> bool
    requires { IsIndexed b.now × HasNamed b.now op × (start < length b.now.ops) }
{
    match op.kind {
        Kind::Get => op.class <= 8,
        Kind::Address => is_sure(b, start, op.a, 8) && (op.b == ANY || is_sure(b, start, op.b, 8)),
        Kind::Alu | Kind::Multiply => {
            is_sure(b, start, op.a, op.width) && is_sure(b, start, op.b, op.width)
        }
        Kind::Shift => {
            is_sure(b, start, op.a, op.width) && (op.b == ANY || is_sure(b, start, op.b, 1))
        }
        Kind::Compare => can_compare(b, start, op),
        _ => false,
    }
}

fn can_compare(b: &Builder, start: u32, op: Op) -> bool
    requires { IsIndexed b.now × HasNamed b.now op × (start < length b.now.ops) }
{
    matches!(op.x / 2, 1 | 2 | 3 | 6 | 7)
        && is_sure(b, start, op.a, op.width)
        && is_sure(b, start, op.b, op.width)
}

fn exists(b: &Builder, start: u32, source: Value) -> bool
    requires { IsIndexed b.now × (start < length b.now.ops) }
{
    source == ANY || source >= start || is_shown(b, start, source, 0)
}

fn is_sure(b: &Builder, start: u32, value: Value, width: u8) -> bool
    requires { IsIndexed b.now × (start < length b.now.ops) × (value < length b.now.ops) }
{
    let op = b.op(value);
    if value == ANY || op.class > 8 {
        false
    } else if value >= start {
        is_whole(op)
    } else {
        is_shown(b, start, value, width)
    }
}

pub fn is_whole(op: Op) -> bool
    ensures { result ≡ is_whole op }
{
    match op.kind {
        Kind::Constant | Kind::Address | Kind::Alu | Kind::Multiply | Kind::Compare => true,
        Kind::Shift => !(op.b == ANY && op.x == SHR && op.width == 8 && op.d % 8 == 0),
        _ => false,
    }
}
