// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks, loops and switches.

ghost {
  from Rattle.specializer.specs.Internal.Building use
    AddsNoLeaf, AddsOwn, ArmsExist, Does, DoesIf, Exits, Forgets, IfSound, IsBlockAt, IsNextArm,
    IsOpenAt, IsWhole, KeepsKnowledge, StaysWhole, arm_count, held_after, held_of, held_values,
    mark_at, nothing_stored, row_of, state_of
};
ghost {
  from Rattle.specializer.specs.Internal.Relinking use
    CanLink, CanRedirect, CountsVariants, FollowsNoEnd, HasArm, HasStoredType, IsOnlyKey,
    LastHasBlock, Links, OnlyNarrows, PopsEnd, Redirects, ShowsVariant, TookBack
};
ghost { from Rattle.specializer.specs.Internal.Scoping use DropsOrEnds, HoldsJoined, MovesExits };
ghost { from Rattle.specializer.specs.Internal.Tables use tables_of };
ghost { from Rattle.specializer.types use code-Op as Kind };
ghost { from Rattle.specializer_passes.specs.Nested use IsNesting };
ghost {
  from Rattle.specializer_rules.specs.Moves use
    ArmOpened, Closed, HasArms, Narrowed, SwitchClosed, joined
};
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleTables.Table use IsIn };

use super::{Arms, Stored, UNKNOWN};
use crate::builder::Builder;
use crate::code::{Instruction, Op, Store, Value, instruction, marker};
use crate::table::{NONE, Table};
use crate::terms::fields;
use limits::MAX_MOVED_EXITS;

/// While a block is open, `a` marks the trail and `b` is its latest exit. An exit's `b` is the one
/// before.
#[never_panics]
pub(crate) fn open_block(b: &mut Builder<'_>) -> u32
    ensures position { result ≡ length b.old.out }
    ensures is {
        b.new ≡ record b.old {
          out = b.old.out ++ [ row_of Kind.Block 64 4294967295 (length b.old.trail) 4294967295 0 ];
        }
    }
{
    let mark = b.trail.len();
    b.out.push(instruction(Op::Block, NONE, mark, NONE, 0))
}

/// A block that nothing exits from is dropped, and what is known in it lasts.
#[never_panics]
pub(crate) fn close_block<level l>(b: &mut Builder<'_>, position: u32)
where
    l >= 1,
    logic l
    requires { IsWhole b.old × IsBlockAt b.old position }
    ensures whole { StaysWhole b.old b.new [] }
    ensures nests {
        (outer : List ℕ)
        → IsNesting (state_of b.old).out (position ∷ outer)
        → IsNesting (state_of b.new).out outer
    }
    ensures does {
        DoesIf
          (IsBlockAt b.old position)
          b.old b.new position
          λ scene old new. Closed scene old new position
    }
    ensures adds { IfSound b.old (IsBlockAt b.old position) (AddsOwn b.old b.new [] []) }
    ensures no_leaf { IfSound b.old (IsBlockAt b.old position) (AddsNoLeaf b.old b.new) }
    ensures knows { KeepsKnowledge b.old b.new ⊎ Forgets b.old b.new (mark_at b.old position) }
    ensures shape { DropsOrEnds b.old b.new position }
{
    take_back_exit(b, position);
    let block = b.out.item(position);
    if block.b == NONE {
        b.out.put(position, marker(Op::Nothing, 0));
    } else {
        b.out.push(instruction(Op::EndBlock, 0, b.is_reachable as u32, 0, position));
        b.forget_since(block.a);
        b.stored = UNKNOWN;
        b.is_reachable = true;
    }
}

/// An exit to the row after it is no exit, unless it follows a block that `pop_end` left.
#[never_panics]
fn take_back_exit(b: &mut Builder<'_>, position: u32)
    requires { position < length b.old.out }
    ensures there { position < length b.new.out }
    ensures step { (b.new ≡ b.old) ⊎ TookBack b.old b.new position }
    ensures fits { length b.new.out < 2 ^ 32 }
{
    let block = b.out.item(position);
    if block.b == b.out.len() - 1 && position < block.b && !follows_end(&b.out, block.b) {
        let earlier = b.out.pop().unwrap().b;
        b.out.put(
            position,
            Instruction {
                b: earlier,
                ..block
            },
        );
        b.is_reachable = true;
    }
}

#[never_panics]
fn follows_end(out: &Table<Instruction>, position: u32) -> bool
    requires { (0 < position) × (position ≤ length out.now) }
    ensures { result ≡ false → FollowsNoEnd out.now position }
{
    matches!(out.item(position - 1).op, Op::EndBlock)
}

#[never_panics]
pub(crate) fn open_loop(b: &mut Builder<'_>) -> u32
    ensures position { result ≡ length b.old.out }
    ensures is {
        b.new ≡ record b.old {
          out = b.old.out ++ [ row_of Kind.Loop 64 0 0 4294967295 0 ];
          stored = nothing_stored;
        }
    }
{
    b.stored = UNKNOWN;
    b.out.push(instruction(Op::Loop, 0, 0, NONE, 0))
}

#[never_panics]
pub(crate) fn close_loop(b: &mut Builder<'_>, position: u32)
    ensures {
        b.new ≡ record b.old {
          out = b.old.out ++ [ row_of Kind.EndLoop 16 0 0 0 position ];
          is_reachable = false;
        }
    }
{
    b.stop(marker(Op::EndLoop, position));
}

/// Exits that would land here go straight to the target.
#[never_panics]
pub(crate) fn exit<level l>(b: &mut Builder<'_>, target: u32)
where
    l >= 1,
    logic l
    requires { IsWhole b.old × IsOpenAt b.old target }
    ensures whole { StaysWhole b.old b.new [] }
    ensures nests {
        (scopes : List ℕ)
        → IsIn target scopes
        → IsNesting (state_of b.old).out scopes
        → IsNesting (state_of b.new).out scopes
    }
    ensures does { Exits b.old b.new target }
    ensures adds { IfSound b.old (IsOpenAt b.old target) (AddsOwn b.old b.new [] []) }
    ensures no_leaf { IfSound b.old (IsOpenAt b.old target) (AddsNoLeaf b.old b.new) }
    ensures keeps { KeepsKnowledge b.old b.new }
    ensures is_over { b.new.is_reachable ≡ false }
    ensures shape { MovesExits b.old b.new target }
{
    while let Some(end) = pop_end(&mut b.out, b.is_reachable) {
        b.is_reachable = end.a != 0;
        redirect(b, end.c, target);
    }
    if b.is_reachable {
        let position = b.out.push(marker(Op::Exit, target));
        link(b, position, target);
        b.is_reachable = false;
    }
}

/// The last row, if it ends a block. One with many exits may stay, or else blocks inside one another
/// would move them over and over.
#[never_panics]
fn pop_end(out: &mut Table<Instruction>, may_stay: bool) -> Option<Instruction>
    requires { (0 < length out.old) × LastHasBlock out.old }
    ensures pops { PopsEnd out.old out.new may_stay result }
    ensures fits { length out.old < 2 ^ 32 }
{
    let last = out.item(out.len() - 1);
    if let Op::EndBlock = last.op {
        if may_stay && has_many_exits(out, last.c) {
            return None;
        }
        out.pop()
    } else {
        None
    }
}

#[never_panics]
fn has_many_exits(out: &Table<Instruction>, block: u32) -> bool
    requires { block < length out.now }
{
    if out.len() - block <= MAX_MOVED_EXITS {
        return false;
    }
    let mut holder = out.item(block);
    for _ in 0..=MAX_MOVED_EXITS {
        // No row is at `NONE`.
        let Some(exit) = out.find(holder.b) else {
            return false;
        };
        holder = exit;
    }
    true
}

#[never_panics]
fn redirect(b: &mut Builder<'_>, block: u32, target: u32)
    requires { CanRedirect b.old.out block target }
    ensures links { Redirects b.old.out b.new.out block target }
    ensures rest { b.new ≡ record b.old { out = b.new.out } }
{
    let mut exit = b.out.item(block).b;
    b.out.put(block, marker(Op::Nothing, 0));
    while exit != NONE {
        let next = b.out.item(exit).b;
        link(b, exit, target);
        exit = next;
    }
}

/// The last of a target's exits stays first in its list.
#[never_panics]
fn link(b: &mut Builder<'_>, exit: u32, target: u32)
    requires { CanLink b.old.out exit target }
    ensures links { Links b.old.out b.new.out exit target }
    ensures rest { b.new ≡ record b.old { out = b.new.out } }
{
    let head = b.out.item(target).b;
    let holder = if head != NONE && head > exit {
        head
    } else {
        target
    };
    let next = b.out.item(holder).b;
    b.out.put(exit, instruction(Op::Exit, 0, 0, next, target));
    let held = b.out.item(holder);
    b.out.put(holder, Instruction { b: exit, ..held });
}

#[never_panics]
pub(crate) fn open_switch(b: &mut Builder<'_>, test: Value, arm_count: u32, first_arm: u32) -> Arms
    ensures is {
        b.new ≡ record b.old {
          out = b.old.out ++ [ row_of Kind.Switch 65 0 test arm_count first_arm ];
          is_reachable = false;
        }
    }
    ensures arms {
        result ≡ record {
          position = length b.old.out;
          count = 0;
          mark = length b.old.trail;
          before = b.old.stored;
          after = None;
        }
    }
{
    let position = b.out.len();
    b.stop(instruction(Op::Switch, 0, test, arm_count, first_arm));
    Arms {
        position,
        count: 0,
        mark: b.trail.len(),
        before: b.stored,
        after: None,
    }
}

#[never_panics]
pub(crate) fn next_arm<level l>(b: &mut Builder<'_>, arms: Arms) -> Arms
where
    l >= 1,
    logic l
    requires { IsWhole b.old × ArmsExist b.old arms × (arms.count < arm_count b.old arms) }
    ensures whole { StaysWhole b.old b.new [] × ArmsExist b.new result }
    ensures does {
        Does b.old b.new λ scene old new.
          ArmOpened scene old new arms.position arms.mark arms.count (held_of arms.before)
    }
    ensures forgets { Forgets b.old b.new arms.mark }
    ensures adds { AddsOwn b.old b.new (held_values arms) (held_values result) }
    ensures no_leaf { AddsNoLeaf b.old b.new }
    ensures row { b.new.out ≡ b.old.out ++ [ row_of Kind.Case 80 0 0 0 arms.position ] }
    ensures is_reachable { b.new.is_reachable ≡ true }
    ensures next { IsNextArm arms b.old result }
    ensures stored { b.new.stored.value ≡ arms.before.value }
{
    let after = end_arm(b, arms);
    b.out.push(marker(Op::Case, arms.position));
    b.is_reachable = true;
    b.stored = arms.before;

    let switch = b.out.item(arms.position);
    let count = b.store.arms.after(arms.count, 1);
    if arms.before.storage != NONE {
        let test = b.source(switch.a);
        if let Op::VariantOf = test.op {
            assume_arm(b, test.a, switch, arms.count);
        }
    }
    Arms {
        count,
        after,
        ..arms
    }
}

#[never_panics]
pub(crate) fn close_switch<level l>(b: &mut Builder<'_>, arms: Arms)
where
    l >= 1,
    logic l
    requires { IsWhole b.old × ArmsExist b.old arms }
    ensures whole { StaysWhole b.old b.new [] }
    ensures does {
        Does b.old b.new λ scene old new.
          SwitchClosed scene old new arms.position arms.mark (joined (held_after arms.after) old)
    }
    ensures adds { AddsOwn b.old b.new (held_values arms) [] }
    ensures no_leaf { AddsNoLeaf b.old b.new }
    ensures forgets { Forgets b.old b.new arms.mark }
    ensures row { b.new.out ≡ b.old.out ++ [ row_of Kind.EndSwitch 16 0 0 0 arms.position ] }
    ensures stored { HoldsJoined b.old b.new arms }
    ensures is_reachable {
        b.new.is_reachable ≡ is_some (joined (held_after arms.after) (state_of b.old))
    }
{
    let after = end_arm(b, arms);
    b.out.push(marker(Op::EndSwitch, arms.position));
    b.is_reachable = after.is_some();
    // Every arm may leave, and then nothing reads this.
    b.stored = after.unwrap_or(UNKNOWN);
}

#[inline]
#[never_panics]
fn end_arm(b: &mut Builder<'_>, arms: Arms) -> Option<Stored>
    requires { (number : ℕ) → IsIn number b.old.trail → number < length b.old.variables }
    ensures forgets { Forgets b.old b.new arms.mark }
    ensures rest { b.new ≡ record b.old { variables = b.new.variables; trail = b.new.trail } }
    ensures after { held_after result ≡ joined (held_after arms.after) (state_of b.old) }
{
    b.forget_since(arms.mark);
    match arms.after {
        _ if !b.is_reachable => arms.after,
        Some(other) if other != b.stored => Some(UNKNOWN),
        _ => Some(b.stored),
    }
}

/// A switch on the value's variant has taken this arm.
#[never_panics]
pub(crate) fn assume_arm<level l>(b: &mut Builder<'_>, value: Value, switch: Instruction, arm: u32)
where
    l >= 1,
    logic l
    requires {
        IsWhole b.old × HasArms (tables_of b.old.store) switch.c switch.b × (arm < switch.b)
    }
    ensures whole { StaysWhole b.old b.new [] }
    ensures does {
        Does b.old b.new λ scene old new. Narrowed scene old new value switch.c switch.b arm
    }
    ensures keeps { KeepsKnowledge b.old b.new }
    ensures adds { AddsOwn b.old b.new [] [] }
    ensures no_leaf { AddsNoLeaf b.old b.new }
    ensures rest { (b.new.out ≡ b.old.out) × (b.new.is_reachable ≡ b.old.is_reachable) }
    ensures only { OnlyNarrows b.old b.new }
{
    if value != b.stored.value || b.stored.storage == NONE {
        return;
    }
    if let Some(variant) = shown_variant(b, switch, arm) {
        b.stored.variant = variant;
    }
}

/// The arm's one key, or the other of two variants.
#[never_panics]
fn shown_variant(b: &mut Builder<'_>, switch: Instruction, arm: u32) -> Option<u32>
    requires arms { HasArms (tables_of b.old.store) switch.c switch.b × (arm < switch.b) }
    requires stored { HasStoredType b.old }
    ensures shows { ShowsVariant b.old b.new switch.c switch.b arm result }
    ensures rest { b.new ≡ record b.old { terms = b.new.terms } }
{
    if is_second_of_two(b, switch.b, arm) {
        let key = only_key(&b.store, switch.c, 0)?;
        return if key > 1 { None } else { Some(1 - key) };
    }
    only_key(&b.store, switch.c, arm)
}

/// Of the arms, and of the variants of what is stored.
#[never_panics]
fn is_second_of_two(b: &mut Builder<'_>, count: u32, arm: u32) -> bool
    requires { HasStoredType b.old }
    ensures steps { CountsVariants b.old b.new count arm result }
    ensures rest { b.new ≡ record b.old { terms = b.new.terms } }
{
    if (arm != 1) | (count != 2) {
        return false;
    }
    let storage = b.out.item(b.stored.storage);
    fields::variant_count(&mut b.terms, storage.c) == 2
}

#[never_panics]
fn only_key(store: &Store<'_>, first: u32, arm: u32) -> Option<u32>
    requires { HasArm (tables_of store.now) (first + arm) }
    ensures { IfSome result (IsOnlyKey (tables_of store.now) (first + arm)) }
{
    let keys = store.arms.later(first, arm);
    if keys.len != 1 {
        return None;
    }
    let key = store.keys.item(keys.start);
    if key > u32::MAX as u128 {
        return None;
    }
    Some(key as u32)
}
