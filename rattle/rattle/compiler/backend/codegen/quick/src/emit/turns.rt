// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test at a loop's head is written again where the loop goes back, in place of the jump.

ghost {
  from Rattle.flat.specs.Internal.Writing.Emitting use
    IsFirstMark, IsGiven, IsNext, IsSized, SameButCode, setup_of
};
ghost {
  from Rattle.flat.specs.Internal.Writing.Heads use
    IsHead, IsKept, Marked, MayRepeat, Repeated, Tested, Turns
};
ghost { from Rattle.flat.specs.Internal.Writing.Ranges use CanWrite };
ghost { from Rattle.flat.specs.Internal.Writing.Tables use CanScan };
ghost { from Rattle.flat.specs.Swept use swept };
ghost { from Rattle.flat_ir.specs.Program use op_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost {
  from Rattle.flat_machine.specs.Internal.Selected use
    IsMarked, has_head, is_repeated, mark, may_repeat, past_label
};
ghost { from RattleLemmas.Options use IfSome };

use crate::emit::places::{lend, life, place};
use crate::emit::{Emitter, binds, compare, is_silent};
use crate::encode::ALWAYS;
use flat_ir::*;

#[derive(Clone, Copy)]
pub struct Head {
    start: u32,
    test: u32,
    /// It is bound after the test.
    label: Label,
}

pub fn first_mark(e: &Emitter<'_>) -> u64
    requires { IsGiven e.now × IsSized e.now }
    ensures { IsFirstMark e.now result }
{
    if e.b.latest_loop == 0 {
        return NONE as u64;
    }
    let mut first = 0;
    for position in 0..e.count {
        first = first.max(past_label(e, position));
    }
    first
}

#[inline(always)]
fn past_label(e: &Emitter<'_>, position: u32) -> u64
    requires { IsGiven e.now × IsSized e.now × (position < e.now.count) }
    ensures { result ≡ past_label (op_at (swept e.now.b.now e.now.s.now) position) }
{
    let op = e.b.op(position);
    if !binds(op) {
        0
    } else if is_silent(op, life(e, position).end) {
        0
    } else {
        op.c as u64 + 1
    }
}

#[inline(always)]
fn is_repeated(kind: Kind) -> bool
    ensures { result ≡ is_repeated kind }
{
    matches!(
        kind,
        Kind::Get | Kind::Address | Kind::Alu | Kind::Shift | Kind::Extend | Kind::Load
    )
}

#[inline(always)]
fn may_repeat(e: &Emitter<'_>, position: u32) -> bool
    requires { IsGiven e.now × IsSized e.now × (position < e.now.count) }
    ensures { result ≡ may_repeat (op_at (swept e.now.b.now e.now.s.now) position) }
{
    let op = e.b.op(position);
    is_repeated(op.kind) | is_silent(op, life(e, position).end)
}

/// Whether an operation of this kind is here, and has code.
#[inline(always)]
fn is_kept(e: &Emitter<'_>, position: u32, kind: Kind) -> bool
    requires {
        (IsGiven e.now × IsSized e.now × (position < e.now.count))
        × ((kind ≡ Kinds.Loop) ⊎ (kind ≡ Kinds.Branch))
    }
    ensures { IsKept e.now position kind result }
{
    let op = e.b.op(position);
    (op.kind == kind) & !is_silent(op, life(e, position).end)
}

fn has_head(e: &Emitter<'_>, test: u32) -> bool
    requires { IsGiven e.now × IsSized e.now × (test < e.now.count) }
    ensures { (given : IsGiven e.now) → result ≡ has_head (setup_of given) 16 test }
{
    for back in 0..test.min(16) {
        let position = test - 1 - back;
        if !may_repeat(e, position) {
            return is_kept(e, position, Kind::Loop);
        }
    }
    false
}

/// The label to bind after this operation, if it is the test at a loop's head, or `NONE`.
#[inline(always)]
pub fn label_after(e: &Emitter<'_>, first: u64, op: Op, test: u32) -> Label
    requires can { CanScan e.now test × IsFirstMark e.now first }
    requires kind {
        let own = op_at (swept e.now.b.now e.now.s.now) test in
        (own.kind ≡ op.kind) × (op.kind ≡ Kinds.Branch → own ≡ op)
    }
    ensures found {
        ¬ (result ≡ 0xffffffff)
        → (given : IsGiven e.now)
        → IsMarked (setup_of given) test × (result ≡ mark (setup_of given) test)
    }
    ensures other {
        result ≡ 0xffffffff → (given : IsGiven e.now) → ¬ IsMarked (setup_of given) test
    }
{
    if op.kind != Kind::Branch {
        NONE
    } else if first >= NONE as u64 {
        NONE
    } else if op.d != 0 {
        NONE
    } else if first + test as u64 >= NONE as u64 {
        NONE
    } else if has_head(e, test) {
        low(first + test as u64)
    } else {
        NONE
    }
}

/// The loop that this operation jumps back to, if it starts with a test.
#[inline(always)]
pub fn head_for(e: &Emitter<'_>, first: u64, op: Op, from: u32) -> Option<Head>
    requires { CanScan e.now from × IsFirstMark e.now first }
    ensures { IfSome result λ head. (op.kind ≡ Kinds.Jump) × IsHead e.now from op head }
{
    if op.kind == Kind::Jump {
        head_of(e, first, op, from)
    } else {
        None
    }
}

fn head_of(e: &Emitter<'_>, first: u64, jump: Op, from: u32) -> Option<Head>
    requires { CanScan e.now from × IsFirstMark e.now first }
    ensures { IfSome result (IsHead e.now from jump) }
{
    if first >= NONE as u64 || jump.c >= e.b.targets.len() {
        return None;
    }
    let start = e.b.targets.item(jump.c).first;
    if start >= from {
        return None;
    } else if !is_kept(e, start, Kind::Loop) {
        return None;
    } else if e.b.op(start).c != jump.c {
        return None;
    } else if !e.out.is_used(jump.c) {
        return None;
    }
    let test = first_other(e, start, from)?;
    if !is_kept(e, test, Kind::Branch) {
        return None;
    }
    let label = label_after(e, first, e.b.op(test), test);
    if label == NONE {
        return None;
    }
    Some(Head { start, test, label })
}

/// The first operation that isn't written twice, if it is near.
fn first_other(e: &Emitter<'_>, start: u32, from: u32) -> Option<u32>
    requires { CanScan e.now from × (start < from) }
    ensures {
        IfSome result λ test.
          ((start < test) × (test < from) × (test ≤ start + 17))
          × MayRepeat (swept e.now.b.now e.now.s.now) start test
    }
{
    for test in start + 1..from.min(start + 17) {
        if !may_repeat(e, test) {
            return Some(test);
        }
    }
    None
}

fn test<level l>(e: &mut Emitter<'_>, op: Op, position: u32, condition: u8, label: Label)
where
    l >= 1,
    logic l
    requires { CanWrite e.old position op × (op.kind ≡ Kinds.Branch) × (condition < 16) }
    ensures same { SameButCode e.old e.new × (e.new.moves.old ≡ e.old.moves.old) }
    ensures tested {
        (given : IsGiven e.old) (call : ℕ)
        → IsNext e.old given position op call
        → Tested (setup_of given) position e.old.out.old e.new.out.old condition label
    }
{
    let (first, second) = (place(e, op.a), place(e, op.b));
    compare(e.out, e.b, op, first, second);
    e.out.jump(condition, label);
}

pub fn mark<level l>(e: &mut Emitter<'_>, op: Op, position: u32, label: Label)
where
    l >= 1,
    logic l
    requires { CanWrite e.old position op × (op.kind ≡ Kinds.Branch) × (op.x < 16) }
    ensures same { SameButCode e.old e.new × (e.new.moves.old ≡ e.old.moves.old) }
    ensures marked {
        (given : IsGiven e.old) (call : ℕ)
        → IsNext e.old given position op call × (label ≡ mark (setup_of given) position)
        → Marked (setup_of given) position e.old.out.old e.new.out.old
    }
{
    test(e, op, position, op.x, op.c);
    e.out.bind(label);
}

pub fn turn<level l>(e: &mut Emitter<'_>, _jump: Op, from: u32, head: Head)
where
    l >= 1,
    logic l
    requires {
        (CanScan e.old from × IsHead e.old from _jump head)
        × ((_jump.kind ≡ Kinds.Jump) × (op_at (swept e.old.b.now e.old.s.now) from ≡ _jump))
        × (e.old.moves.old ≡ [])
    }
    ensures same { SameButCode e.old e.new × (e.new.moves.old ≡ []) }
    ensures turns {
        (given : IsGiven e.old) → Turns (setup_of given) from e.old.out.old e.new.out.old
    }
{
    let oldest = e.oldest;
    e.oldest = 0;
    for position in head.start + 1..head.test {
        repeat(e, position);
    }
    let op = e.b.op(head.test);
    test(e, op, head.test, op.x ^ 1, head.label);
    e.out.jump(ALWAYS, op.c);
    e.oldest = oldest;
}

fn repeat<level l>(e: &mut Emitter<'_>, position: u32)
where
    l >= 1,
    logic l
    requires {
        CanScan e.old position
        × ((e.old.oldest ≡ 0) × (e.old.moves.old ≡ []))
        × (may_repeat (op_at (swept e.old.b.now e.old.s.now) position) ≡ true)
    }
    ensures same { SameButCode e.old e.new × (e.new.moves.old ≡ []) }
    ensures repeated {
        (given : IsGiven e.old) → Repeated (setup_of given) position e.old.out.old e.new.out.old
    }
{
    let op = lend(e.b, position);
    if !is_silent(*op, life(e, position).end) {
        e.operation(op, position);
    }
}
