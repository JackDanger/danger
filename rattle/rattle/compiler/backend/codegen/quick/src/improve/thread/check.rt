// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether the ways do what the old program does.

ghost { from Rattle.flat.specs.Dispatching use head_at, searches_of };
ghost { from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed };
ghost { from Rattle.flat.specs.Passes.Bypassing use Decides, IsBypass, IsHoist, IsTaken, Leaves };
ghost {
  from Rattle.flat.specs.Threading use
    CanVerify, EndsWithLabel, HasFollowed, HasRerun, HasRoom, IsGap, IsMarked, IsMarker, IsRight,
    IsVerified, Repeats, ReplacesTest, holding_of, plan_of
};
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Program use is_label, is_loop, op_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from RattleLemmas.Tests use IsTrue };

use super::picks::check::is_pick;
use super::plan::Search;
use super::walk::{Walk, is_simple, is_still, place_after};
use crate::builder::Builder;
use crate::dispatch::{Head, has_room, moved};
use flat_ir::*;

pub fn may_thread(b: &Builder, search: &Search, walk: &mut Walk) -> bool
    requires { CanVerify b.now search.now }
    ensures { IsTrue result → IsVerified b.now search.now }
{
    if !has_room(b, &search.plan) || search.are_inside.item(b.position()) {
        return false;
    }
    for position in 0..b.position() {
        if !is_right(b, search, walk, position) {
            return false;
        }
    }
    true
}

#[inline(always)]
fn is_right(b: &Builder, search: &Search, walk: &mut Walk, position: u32) -> bool
    requires { CanVerify b.now search.now × (position < length b.now.ops) × HasRoom search.now }
    ensures { IsTrue result → IsRight b.now search.now position }
{
    if is_untouched(b, search, position) {
        return true;
    }
    is_changed_well(b, search, walk, position)
}

/// Most operations only move.
#[inline(always)]
fn is_untouched(_b: &Builder, search: &Search, position: u32) -> bool
    requires { CanVerify _b.now search.now × (position < length _b.now.ops) × HasRoom search.now }
    ensures { IsTrue result → IsRight _b.now search.now position }
{
    let plan = &search.plan;
    let (here, next) = (plan.shifted(position), plan.shifted(position + 1));
    if next as u64 != here as u64 + 1 {
        false
    } else if plan.len_at(position + 1) != 0 {
        false
    } else if plan.head(position).len != 0 {
        false
    } else {
        is_unmarked(_b, search, position)
    }
}

#[inline(always)]
fn is_unmarked(_b: &Builder, search: &Search, position: u32) -> bool
    requires { CanVerify _b.now search.now × (position < length _b.now.ops) }
    ensures { IsTrue result → IsMarked _b.now search.now position }
{
    !search.are_inside.item(position)
        && !search.are_dropped.item(position)
        && !search.are_inside.item(position + 1)
}

#[inline(never)]
fn is_changed_well(b: &Builder, search: &Search, walk: &mut Walk, position: u32) -> bool
    requires { CanVerify b.now search.now × (position < length b.now.ops) × HasRoom search.now }
    ensures { IsTrue result → IsRight b.now search.now position }
{
    let plan = &search.plan;
    let (here, next) = (plan.shifted(position), plan.shifted(position + 1));
    if next as u64 != here as u64 + 1 + plan.len_at(position + 1) as u64 {
        return false;
    } else if !is_marked(b, search, position) {
        return false;
    }
    let head = plan.head(position);
    if head.len == 0 {
        true
    } else if !is_gap(b, search, position, head) {
        false
    } else if b.op(position).kind == Kind::Set {
        is_bypass(b, search, walk, position, head)
    } else if b.op(position).kind == Kind::Branch {
        is_pick(b, search, position, head)
    } else {
        is_hoist(b, search, walk, position, head)
    }
}

#[inline(always)]
fn is_marked(b: &Builder, search: &Search, position: u32) -> bool
    requires { CanVerify b.now search.now × (position < length b.now.ops) }
    ensures { IsTrue result → IsMarked b.now search.now position }
{
    let kind = b.op(position).kind;
    if search.are_inside.item(position) {
        position > 0
            && !matches!(kind, Kind::Label | Kind::Loop)
            && (kind == Kind::Branch || !search.are_dropped.item(position))
    } else {
        !search.are_dropped.item(position)
            && (search.plan.len_at(position) > 0 || !search.are_inside.item(position + 1))
    }
}

fn is_gap(b: &Builder, search: &Search, start: u32, head: Head) -> bool
    requires {
        CanVerify b.now search.now
        × ((start < length b.now.ops) × HasRoom search.now)
        × ((head ≡ head_at search.now.plan start) × (0 < head.len))
    }
    ensures { IsTrue result → IsGap b.now search.now start head }
{
    let plan = &search.plan;
    head.offset as u64 + head.len as u64 <= plan.ops.len() as u64
        && head.len <= plan.shifted(start)
        && start < head.value
        && head.value < b.position()
        && (new_op(search, start, head, head.len - 1).c as u64)
            < plan.first_label as u64 + plan.landings.len() as u64
}

#[inline(always)]
fn new_op(search: &Search, _start: u32, head: Head, index: u32) -> Op
    requires {
        (head ≡ head_at search.now.plan _start)
        × (index < head.len)
        × ((head.offset + head.len ≤ length search.now.plan.ops)
            × (length search.now.plan.ops < 2 ^ 31))
    }
    ensures { result ≡ (searches_of search.now.plan).op _start index }
{
    search.plan.ops.item(head.offset + index)
}

fn is_marker(op: Op, kind: Kind) -> bool
    ensures { IsTrue result → IsMarker op kind }
{
    op.kind == kind && op.a == ANY && op.b == ANY && op.class <= 8
}

/// Walks to the end of the way, past this many new operations.
fn follow(b: &Builder, search: &Search, walk: &mut Walk, start: u32, head: Head, count: u32) -> bool
    requires { CanVerify b.now search.now × IsGap b.now search.now start head × (count < head.len) }
    ensures { IsTrue result → HasFollowed b.now search.now start walk.new head.value count }
{
    walk.held.clear();
    walk.begin(start, search.plan.shifted(start) - head.len);
    while walk.position != head.value || walk.index != count {
        if walk.position >= b.position() {
            return false;
        } else if walk.position != head.value && walk.skip(b, &search.plan) {
            continue;
        } else if walk.index >= count {
            return false;
        }
        let new = new_op(search, start, head, walk.index);
        if !walk.take(b, &search.plan, &search.lives, new) {
            return false;
        }
    }
    true
}

fn is_bypass(b: &Builder, search: &Search, walk: &mut Walk, start: u32, head: Head) -> bool
    requires { CanVerify b.now search.now × IsGap b.now search.now start head }
    ensures { IsTrue result → IsBypass (program_of b.now) (plan_of search.now) start }
{
    let jump = new_op(search, start, head, head.len - 1);
    if !sets_value(b.op(start)) {
        return false;
    } else if !is_marker(jump, Kind::Jump) {
        return false;
    } else if !follow(b, search, walk, start, head, head.len - 1) {
        return false;
    }
    leaves(b, search, walk, start, jump.c)
}

fn sets_value(op: Op) -> bool
    ensures { IsTrue result → (op.kind ≡ Kinds.Set) × ¬ (op.a ≡ 0) }
{
    op.kind == Kind::Set && op.a != ANY
}

fn leaves(b: &Builder, search: &Search, walk: &mut Walk, _start: u32, label: Label) -> bool
    requires {
        CanVerify b.now search.now
        × HasFollowed b.now search.now _start walk.old walk.old.position walk.old.index
        × ((walk.old.position < length b.now.ops) × HasRoom search.now)
    }
    ensures {
        IsTrue result
        → Leaves
            (program_of b.now)
            (plan_of search.now)
            walk.old.position walk.old.cells
            (holding_of walk.old.held)
            label
    }
{
    let position = walk.position;
    let op = b.at(position);
    if goes_back(b, walk, op, label) {
        return is_loop(b, label);
    } else if walk.latest >= position {
        return false;
    } else if is_label(op, label) {
        return true;
    }
    let head = search.plan.head(position);
    if !is_simple(op) {
        return false;
    } else if head.len == 0 {
        return false;
    } else if !is_gap(b, search, position, head) {
        return false;
    } else if new_op(search, position, head, head.len - 1).c != label {
        return false;
    } else if !rerun(b, search, walk, position, head.value) {
        return false;
    }
    is_decided(b, walk, b.at(head.value), false)
}

fn is_label(op: Op, label: Label) -> bool
    ensures { IsTrue result → is_label label op ≡ true }
{
    op.kind == Kind::Label && op.c == label
}

fn goes_back(b: &Builder, walk: &Walk, op: Op, label: Label) -> bool
    requires { IsIndexed b.now × HasNamed b.now op }
    ensures {
        IsTrue result
        → (IsTaken (program_of b.now) walk.now.cells op × (op.c ≡ label))
          × ((walk.now.latest < 2 ^ 32 - 1) × (label < length b.now.targets))
    }
{
    if op.c != label || walk.latest == NONE {
        false
    } else if op.kind == Kind::Jump {
        true
    } else {
        is_decided(b, walk, op, true)
    }
}

fn is_decided(b: &Builder, walk: &Walk, op: Op, is_taken: bool) -> bool
    requires { IsIndexed b.now × HasNamed b.now op }
    ensures { IsTrue result → Decides (program_of b.now) walk.now.cells op is_taken }
{
    match walk.decided(b, op) {
        Some(answer) => answer == is_taken,
        None => false,
    }
}

fn is_loop(b: &Builder, label: Label) -> bool
    requires { label < length b.now.targets }
    ensures {
        IsTrue result → (first : ℕ) × (is_loop label (op_at (program_of b.now) first) ≡ true)
    }
{
    let first = b.targets.item(label).first;
    if first >= b.position() {
        return false;
    }
    let op = b.op(first);
    op.kind == Kind::Loop && op.c == label
}

fn is_hoist(b: &Builder, search: &Search, walk: &mut Walk, start: u32, head: Head) -> bool
    requires { CanVerify b.now search.now × IsGap b.now search.now start head }
    ensures { IsTrue result → IsHoist (program_of b.now) (plan_of search.now) start }
{
    let branch = head.value;
    let test = b.at(branch);
    if !replaces_test(b, search, start, head) {
        return false;
    } else if !ends_with_label(b, search, start, head) {
        return false;
    }
    let Some(to) = place_after(b, &search.plan, test.c, branch) else {
        return false;
    };
    walk.held.clear();
    if !rerun(b, search, walk, start, branch) {
        return false;
    } else if !follow(b, search, walk, start, head, head.len - 2) {
        return false;
    } else if walk.latest >= to {
        return false;
    }
    let new = new_op(search, start, head, head.len - 2);
    walk.is_copy(b, &search.plan, test, new)
}

fn replaces_test(b: &Builder, search: &Search, start: u32, head: Head) -> bool
    requires { CanVerify b.now search.now × IsGap b.now search.now start head }
    ensures { IsTrue result → ReplacesTest b.now search.now start head }
{
    head.len >= 2
        && is_simple(b.op(start))
        && b.op(head.value).kind == Kind::Branch
        && search.are_dropped.item(head.value)
        && !search.are_inside.item(head.value + 1)
}

fn ends_with_label(_b: &Builder, search: &Search, start: u32, head: Head) -> bool
    requires { IsGap _b.now search.now start head }
    ensures { IsTrue result → EndsWithLabel search.now start head }
{
    let label = new_op(search, start, head, head.len - 1);
    is_marker(label, Kind::Label) && search.plan.landing(label.c) == Some((start, head.len - 1))
}

/// Walks the operations up to the branch, beside themselves in their new places.
fn rerun(b: &Builder, search: &Search, walk: &mut Walk, start: u32, branch: u32) -> bool
    requires {
        CanVerify b.now search.now
        × ((start < branch) × (branch < length b.now.ops))
        × (branch ≡ (head_at search.now.plan start).value)
        × ((searches_of search.now.plan).shift 0 ≡ 0)
    }
    ensures {
        IsTrue result → HasRerun b.now search.now start (holding_of walk.old.held) walk.new branch
    }
{
    walk.begin(start, search.plan.shifted(start));
    while walk.position < branch {
        if !repeat(b, search, walk) {
            return false;
        }
    }
    true
}

fn repeat(b: &Builder, search: &Search, walk: &mut Walk) -> bool
    requires {
        CanVerify b.now search.now
        × (walk.old.position < length b.now.ops)
        × ((searches_of search.now.plan).shift 0 ≡ 0)
    }
    ensures { IsTrue result → Repeats b.now search.now walk.old walk.new }
{
    let (plan, position) = (&search.plan, walk.position);
    let op = b.at(position);
    let new = moved(plan, op);
    if walk.base as u64 + walk.index as u64 != plan.shifted(position) as u64 {
        return false;
    } else if plan.shifted(position) == NONE {
        return false;
    } else if plan.len_at(position + 1) != 0 {
        return false;
    } else if !is_still(op) {
        return walk.copy(b, plan, &search.lives, new);
    } else if position <= walk.start {
        return false;
    } else if op.kind == Kind::Nothing {
        walk.index += 1;
        walk.position += 1;
        return true;
    } else if !walk.name(b, position, new) {
        return false;
    }
    walk.position += 1;
    true
}
