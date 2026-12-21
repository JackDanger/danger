// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Guesses how often a loop runs. Any answer gives right code.

ghost { from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::Builder;
use crate::fold::{self, widened};
use flat_ir::*;
use limits::{MAX_STEPS_TO_A_COUNTER, MAX_UNROLLED_OPERATIONS, MAX_UNROLLED_TESTS};

/// What a loop does with the variable that its first branch tests.
#[derive(Clone, Copy)]
struct Counter {
    step: u64,
    /// Whether the run leaves when the branch is taken.
    leaves_if: bool,
    len: u32,
}

/// How often the loop makes its first test, the last time to leave. Zero if it had better stay.
#[inline(always)]
pub fn turns(b: &Builder, label: Label) -> u32
    requires { IsIndexed b.now × (label < length b.now.targets) }
{
    let start = b.targets.item(label).first;
    if start < b.position() && b.op(start).kind == Kind::Loop {
        tests_from(b, start).unwrap_or(0)
    } else {
        0
    }
}

fn tests_from(b: &Builder, start: u32) -> Option<u32>
    requires { IsIndexed b.now × (start < length b.now.ops) }
{
    let test = first_effect(b, start)?;
    let branch = b.at(test);
    let read = b.at(branch.a);
    if branch.kind != Kind::Branch || read.kind != Kind::Get || branch.a < start {
        return None;
    }
    let limit = limit(b, start, branch.b)?;
    let mut value = first_value(b, start, read.c)?;
    let counter = counter(b, start, test, read.c)?;

    for tests in 1..MAX_UNROLLED_TESTS.min(MAX_UNROLLED_OPERATIONS / counter.len) + 1 {
        if verdict(branch, value, limit)? == counter.leaves_if {
            return Some(tests);
        }
        value = value.wrapping_add(counter.step);
    }
    None
}

/// A constant, or a variable that has one when the loop begins.
fn limit(b: &Builder, start: u32, value: Value) -> Option<u64>
    requires { IsIndexed b.now × (start < length b.now.ops) × (value < length b.now.ops) }
{
    let op = b.at(value);
    if op.kind == Kind::Get && value > start {
        first_value(b, start, op.c)
    } else {
        fold::bits(b, value)
    }
}

fn first_effect(b: &Builder, start: u32) -> Option<u32>
    requires { IsIndexed b.now × (start < length b.now.ops) }
    ensures { IfSome result λ position. (start < position) × (position < length b.now.ops) }
{
    for position in start + 1..b.position() {
        if has_effect(b.op(position).kind) {
            return Some(position);
        }
    }
    None
}

fn has_effect(kind: Kind) -> bool {
    use Kind::{Atomic, Barrier, Call, Copy, Expose, Outgoing, Return, Set, Store, Unreachable};
    matches!(
        kind,
        Store | Atomic | Copy | Expose | Barrier | Set | Outgoing | Call | Return | Unreachable
    ) || has_label(kind)
}

fn has_label(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Label | Kind::Loop | Kind::EndLoop | Kind::Jump | Kind::Branch
    )
}

fn first_value(b: &Builder, start: u32, variable: Variable) -> Option<u64>
    requires { IsIndexed b.now × (start < length b.now.ops) }
{
    for back in 1..start.min(MAX_STEPS_TO_A_COUNTER) {
        let op = b.at(start - back);
        if has_label(op.kind) {
            return None;
        } else if op.kind == Kind::Set && op.c == variable && op.a != ANY {
            return fold::bits(b, op.a);
        }
    }
    None
}

/// The variable has to be set once in the loop, and one side of the test has to jump away at once.
fn counter(b: &Builder, start: u32, test: u32, variable: Variable) -> Option<Counter>
    requires { IsIndexed b.now × (start < test) × (test < length b.now.ops) }
    ensures { IfSome result λ it. 0 < it.len }
{
    let label = b.op(test).c;
    let (mut step, mut leaves_if) = (None, !jumps_next(b, test));
    for position in test + 1..b
        .position()
        .min(start.saturating_add(MAX_UNROLLED_OPERATIONS / 2))
    {
        let op = b.at(position);
        match op.kind {
            Kind::EndLoop => {
                let len = position - start;
                return Some(Counter {
                    step: step?,
                    leaves_if,
                    len,
                });
            }
            Kind::Loop => return None,
            Kind::Label if op.c == label && leaves_if != jumps_next(b, position) => return None,
            Kind::Set if op.c == variable => {
                if step.is_some() {
                    return None;
                }
                step = Some(step_of(b, b.at(op.a), variable)?);
            }
            _ => {}
        }
    }
    None
}

fn jumps_next(b: &Builder, position: u32) -> bool
    requires { IsIndexed b.now × (position < length b.now.ops) }
{
    position + 1 < b.position() && b.op(position + 1).kind == Kind::Jump
}

fn step_of(b: &Builder, sum: Op, variable: Variable) -> Option<u64>
    requires { IsIndexed b.now × HasNamed b.now sum }
{
    let read = b.op(sum.a);
    if read.kind != Kind::Get || read.c != variable {
        return None;
    }
    match sum.kind {
        Kind::Address if sum.b == ANY => Some(widened(sum.d)),
        Kind::Alu if sum.x == ADD => fold::bits(b, sum.b),
        Kind::Alu if sum.x == SUB => Some(fold::bits(b, sum.b)?.wrapping_neg()),
        _ => None,
    }
}

/// Small numbers compare alike with and without a sign.
fn verdict(branch: Op, left: u64, right: u64) -> Option<bool> {
    if left >= 1 << 31 || right >= 1 << 31 {
        return None;
    }
    match branch.x {
        EQUAL => Some(left == right),
        NOT_EQUAL => Some(left != right),
        BELOW | LESS => Some(left < right),
        ABOVE_OR_EQUAL | GREATER_OR_EQUAL => Some(left >= right),
        BELOW_OR_EQUAL | LESS_OR_EQUAL => Some(left <= right),
        ABOVE | GREATER => Some(left > right),
        _ => None,
    }
}
