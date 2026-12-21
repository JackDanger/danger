// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Leaves storage in memory if moving it whole, part by part, would cost more than its fields gain.

ghost { from Rattle.mir_optimizer.specs.Promote.Growing use Narrows };
ghost { from Rattle.mir_optimizer.specs.Promote.Plans use Has };
ghost { from Rattle.mir_optimizer.specs.Promote.Proposing use StartsBelow };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use super::plan::{PartId, Plan};
use super::propose::{Step, follow, refuse};
use crate::table::Table;
use mir::{Body, Local, Operand, Preorder, Rvalue, Statement};
use std::collections::HashMap;

/// A storage may have this many parts moved, or so many for each access if that is more.
const FREE_MOVES: u32 = 512;

const MOVES_PER_ACCESS: u32 = 16;

/// A store of a value that was put together here counts as this share of a move, since most fold.
const SHARES: u32 = 4;

/// An access in a loop counts this many times more, up to so many parts moved, unless a loop moves
/// the whole too.
const TURNS: u32 = 8;

const MOST_FOR_LOOPS: u32 = 4 * FREE_MOVES;

#[derive(Clone, Copy)]
struct Weight {
    /// The parts that a move of this one goes through.
    size: u32,
    /// Its own moves, in shares.
    moves: u32,
    /// The parts that moves inside it go through, in shares, and for a storage its own too.
    moved: u32,
    accesses: u32,
}

pub fn refuse_moved(plan: &mut Plan, steps: &Table<Step>, body: &Body<'_>)
    requires { All (StartsBelow (length plan.old.roots)) steps.now }
    ensures { Narrows plan.old plan.new }
{
    let mut weights = weights(plan, steps);
    if add_up(plan, &mut weights) <= FREE_MOVES {
        return;
    }
    let repeated = repeated(body.clone());
    for id in 0..plan.parts.len() {
        let part = plan.part(id);
        if part.parent >= id && !is_cheap(weights.item(id), repeated.get(&part.index)) {
            refuse(plan, id);
        }
    }
}

fn is_cheap(weight: Weight, repeated: Option<&Repeated>) -> bool {
    let allowed = weight.accesses.saturating_mul(MOVES_PER_ACCESS);
    let again = match repeated {
        Some(it) if !it.is_moved => it.fields.saturating_mul(TURNS * MOVES_PER_ACCESS),
        _ => 0,
    };
    let for_loops = allowed.saturating_add(again).min(MOST_FOR_LOOPS);
    weight.moved / SHARES <= allowed.max(for_loops).max(FREE_MOVES)
}

/// What loops do with a storage.
#[derive(Clone, Copy)]
struct Repeated {
    /// Loads and stores inside it.
    fields: u32,
    is_moved: bool,
}

/// By the storage's pointer.
fn repeated(body: Body<'_>) -> HashMap<Local, Repeated> {
    let mut found = HashMap::new();
    let mut walk = Preorder::new(body, false);
    while let Some(statement) = &walk.next_untagged() {
        let is_in_loop = walk.tag();
        if let Statement::Assign(_, Rvalue::Load(place)) | Statement::Store(place, _) = statement
            && let Operand::Copy(pointer) = place.pointer
            && is_in_loop
        {
            let (fields, is_moved) = match found.get(&pointer) {
                Some(&Repeated { fields, is_moved }) => (fields, is_moved),
                None => (0, false),
            };
            let new = Repeated {
                fields: fields.saturating_add(1),
                is_moved: is_moved || place.projections.len() == 0,
            };
            found.insert(pointer, new);
        }
        walk.enter(
            statement,
            is_in_loop || matches!(statement, Statement::Loop(_)),
        );
    }
    found
}

fn weights(plan: &Plan, steps: &Table<Step>) -> Table<Weight>
    requires { All (StartsBelow (length plan.now.roots)) steps.now }
    ensures { length result ≡ length plan.now.parts }
{
    let unused = Weight {
        size: 1,
        moves: 0,
        moved: 0,
        accesses: 0,
    };
    let mut weights = Table::filled(plan.parts.len(), unused);
    let mut reached = None;
    for index in 0..steps.len() {
        let step = steps.item(index);
        reached = follow(plan, reached, step);
        note(&mut weights, reached, step);
    }
    weights
}

fn note(weights: &mut Table<Weight>, reached: Option<PartId>, step: Step)
    requires { IfSome reached λ id. id < length weights.old }
    ensures { length weights.new ≡ length weights.old }
{
    let Some(id) = reached else {
        return;
    };
    let (moves, accesses) = match step {
        Step::From(_) => (0, 1),
        Step::Loaded => (SHARES, 0),
        Step::Stored => (1, 0),
        Step::Filled => (SHARES - 1, 0),
        Step::Into(_) | Step::Lent => return,
    };
    let old = weights.item(id);
    let new = Weight {
        moves: old.moves.saturating_add(moves),
        accesses: old.accesses.saturating_add(accesses),
        ..old
    };
    weights.put(id, new);
}

/// Adds each part's weight to its holder's, and returns the most parts that a storage has moved.
fn add_up(plan: &Plan, weights: &mut Table<Weight>) -> u32
    requires { length weights.old ≡ length plan.now.parts }
    ensures { length weights.new ≡ length weights.old }
{
    let (mut id, mut most) = (plan.parts.len(), 0);
    // A part comes after the one that holds it.
    while id > 0 {
        id -= 1;
        most = add_part(plan, weights, id).max(most);
    }
    most / SHARES
}

fn add_part(plan: &Plan, weights: &mut Table<Weight>, id: PartId) -> u32
    requires part { Has plan.now id }
    requires count { length weights.old ≡ length plan.now.parts }
    ensures { length weights.new ≡ length weights.old }
{
    let (part, own) = (plan.part(id), weights.item(id));
    let moved = own.moves.saturating_mul(own.size).saturating_add(own.moved);
    if part.parent >= id {
        weights.put(id, Weight { moved, ..own });
        return moved;
    }
    let holder = weights.item(part.parent);
    let size = if part.view.is_seen { 0 } else { own.size };
    let new = Weight {
        size: holder.size.saturating_add(size),
        moved: holder.moved.saturating_add(moved),
        ..holder
    };
    weights.put(part.parent, new);
    moved
}
