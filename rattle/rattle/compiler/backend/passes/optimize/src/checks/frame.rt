// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The limit on a new function's frame, so that inlining doesn't blow it up. Nothing is proved of it.
//!
//! It is twice a loose count of the original's locals, storage and arguments.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    AreTyped, HasItsTerms, IsTyped, StatementIn, terms_of
};
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, count_of };

use crate::terms::{Sizes, TermId, Terms};
use crate::walk::holds_bodies;
use limits::MAX_STORAGE_ROOM;
use mir::{Body, Function, List, Preorder, Statement, Ty};

const FRAME_ROOM: u64 = 256;

const LOCAL_ROOM: u64 = 96;

const ARGUMENT_ROOM: u64 = 16;

const WORD: u64 = 8;

pub fn frame_limit(original: &Function<'_>, instance: TermId, spare: &mut Terms<'_>) -> u64
    requires instance { instance < count_of spare.old }
    requires typed { HasItsTerms original.now }
{
    let Some(mut sizes) = Sizes::take(spare, &original.generics, instance) else {
        return 0;
    };
    let room = function_room(original, &mut sizes);
    sizes.give_back(spare);
    room.saturating_mul(2)
}

/// At least what the one-pass backend gives the variables of `least` bytes or more: a word more
/// than the size of each.
pub fn variables_bytes(
    function: &Function<'_>,
    least: u64,
    instance: TermId,
    spare: &mut Terms<'_>,
) -> u64
    requires instance { instance < count_of spare.old }
    requires typed { HasItsTerms function.now }
{
    let Some(mut sizes) = Sizes::take(spare, &function.generics, instance) else {
        return 0;
    };
    let bytes = bytes_from(least, function.variables.clone(), &mut sizes);
    sizes.give_back(spare);
    bytes
}

fn bytes_from(least: u64, mut tys: List<'_, Ty>, sizes: &mut Sizes<'_>) -> u64
    requires { AreTyped (length sizes.old.environment) tys }
    ensures { sizes.new.environment ≡ sizes.old.environment }
{
    let mut bytes = 0u64;
    while let Some(ty) = tys.next() {
        let own = room_for(ty, sizes).saturating_sub(LOCAL_ROOM);
        if own >= least {
            bytes = bytes.saturating_add(own).saturating_add(WORD);
        }
    }
    bytes
}

/// A coroutine counts as it is written, since resuming it only copies what follows each label.
fn function_room(function: &Function<'_>, sizes: &mut Sizes<'_>) -> u64
    requires { HasItsTerms function.now × (length sizes.old.environment ≡ terms_of function.now) }
{
    let parameters = locals_room(function.parameters.clone(), sizes);
    let variables = locals_room(function.variables.clone(), sizes);
    let body = body_room(function.body.clone(), sizes);
    let fixed = FRAME_ROOM.saturating_add(parameters.saturating_add(variables));
    fixed.saturating_add(body.saturating_mul(2))
}

fn locals_room(mut tys: List<'_, Ty>, sizes: &mut Sizes<'_>) -> u64
    requires { AreTyped (length sizes.old.environment) tys }
    ensures { sizes.new.environment ≡ sizes.old.environment }
{
    let mut room = 0u64;
    while let Some(ty) = tys.next() {
        room = room.saturating_add(room_for(ty, sizes));
    }
    room
}

/// A type whose size isn't known counts as empty.
fn room_for(ty: Ty, sizes: &mut Sizes<'_>) -> u64
    requires { IsTypeBelow (length sizes.old.environment) ty }
    ensures { sizes.new.environment ≡ sizes.old.environment }
{
    match sizes.of(ty) {
        Some(bytes) => LOCAL_ROOM.saturating_add(bytes),
        None => LOCAL_ROOM,
    }
}

/// The most that a call or a storage needs, together with the storages around it.
fn body_room(body: Body<'_>, sizes: &mut Sizes<'_>) -> u64
    requires { IsTyped (length sizes.old.environment) (body_of body) }
    ensures { sizes.new.environment ≡ sizes.old.environment }
{
    let mut room = 0u64;
    let mut walk = Preorder::new(body, 0u64);
    while let Some(statement) = &walk.next_untagged() {
        let here = walk.tag().saturating_add(own_room(statement, sizes));
        room = room.max(here);
        if holds_bodies(statement) {
            walk.enter(statement, here);
        }
    }
    room
}

fn own_room(statement: &Statement<'_>, sizes: &mut Sizes<'_>) -> u64
    requires { StatementIn (length sizes.old.environment) (statement_of statement.now) }
    ensures { sizes.new.environment ≡ sizes.old.environment }
{
    match statement {
        Statement::Call(_, _, arguments) => ARGUMENT_ROOM.saturating_mul(arguments.len() as u64),
        Statement::WithStorage(_, ty, _) => room_for(*ty, sizes).min(MAX_STORAGE_ROOM),
        _ => 0,
    }
}
