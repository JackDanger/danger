// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses the storage that gets a spare variable of its type, in whose home a backend may keep it.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use IsTyped, StatementIn };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    IsAllowed, IsScoped, Lists, NamesOnly, PlaceNames, below
};
ghost { from RattleLemmas.Quantifiers use All };

use crate::reads::{add_mentions, add_place};
use crate::table::Table;
use mir::{Body, Local, Operand, Place, Preorder, Rvalue, Statement, TermIndex, Ty};

/// A backend looks through them at each statement.
const MOST: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    None,
    Root,
    Other,
}

/// The types of the storage whose pointer only loads and stores name, as the root of a place.
pub fn spare_types(body: Body<'_>, parameters: usize, variables: usize) -> Vec<TermIndex>
    requires { IsScoped (parameters + variables) (body_of body) }
    ensures { (count : ℕ) → IsTyped count (body_of body) → All (below count) result }
{
    let mut uses = vec![Use::None; parameters];
    uses.append(&mut vec![Use::None; variables]);
    let storages = survey(body, &mut uses);
    let mut wanted = Vec::new();
    for &(pointer, term) in storages.as_slice() {
        if wanted.len() < MOST && uses[pointer as usize] == Use::Root {
            wanted.push(term);
        }
    }
    wanted
}

/// Notes each use, and lists the storage.
fn survey(body: Body<'_>, uses: &mut Vec<Use>) -> Vec<(Local, TermIndex)>
    requires { IsScoped (length uses.old) (body_of body) }
    ensures listed { All (λ it. it.0 < length uses.new) result }
    ensures typed {
        (count : ℕ) → IsTyped count (body_of body) → All (λ it. it.1 < count) result
    }
{
    let (mut storages, mut named) = (Vec::new(), Table::new());
    let mut walk = Preorder::new(body, ());
    while let Some(statement) = walk.next_untagged() {
        list_storage(&statement, &mut storages);
        // Nothing names a pointer before its storage begins.
        if !storages.is_empty() {
            note_uses(&statement, uses, &mut named);
        }
        walk.enter(&statement, ());
    }
    storages
}

fn list_storage(statement: &Statement<'_>, storages: &mut Vec<(Local, TermIndex)>)
    ensures listed {
        (count : ℕ)
        → NamesOnly (below count) (statement_of statement.now)
        → All (λ it. it.0 < count) storages.old
        → All (λ it. it.0 < count) storages.new
    }
    ensures typed {
        (count : ℕ)
        → StatementIn count (statement_of statement.now)
        → All (λ it. it.1 < count) storages.old
        → All (λ it. it.1 < count) storages.new
    }
{
    if let Statement::WithStorage(pointer, Ty::Term(term), _) = statement {
        storages.push((*pointer, *term));
    }
}

fn note_uses(statement: &Statement<'_>, uses: &mut Vec<Use>, named: &mut Table<Local>)
    requires { NamesOnly (below (length uses.old)) (statement_of statement.now) }
    ensures { length uses.new ≡ length uses.old }
{
    match statement {
        Statement::Assign(local, Rvalue::Load(place)) => {
            note_access(place, Operand::Copy(*local), uses, named)
        }
        Statement::Store(place, value) => note_access(place, *value, uses, named),
        Statement::WithStorage(..) => {}
        other => note_mentions(other, uses, named),
    }
}

fn note_mentions(statement: &Statement<'_>, uses: &mut Vec<Use>, named: &mut Table<Local>)
    requires { NamesOnly (below (length uses.old)) (statement_of statement.now) }
    ensures { length uses.new ≡ length uses.old }
{
    named.truncate(0);
    add_mentions(statement, named);
    note_others(named, uses);
}

/// A load into `value`, or a store of it.
fn note_access(place: &Place<'_>, value: Operand, uses: &mut Vec<Use>, named: &mut Table<Local>)
    requires place { PlaceNames (below (length uses.old)) (place_of place.now) }
    requires value { IsAllowed (below (length uses.old)) (operand_of value) }
    ensures { length uses.new ≡ length uses.old }
{
    note(place.pointer, Use::Root, uses);
    note(value, Use::Other, uses);
    let steps = Place {
        pointer: Operand::Constant(Ty::RawPointer, 0),
        ty: place.ty,
        projections: place.projections.clone(),
    };
    named.truncate(0);
    add_place(&steps, named);
    note_others(named, uses);
}

fn note_others(named: &mut Table<Local>, uses: &mut Vec<Use>)
    requires { Lists (below (length uses.old)) named.old }
    ensures { length uses.new ≡ length uses.old }
{
    while let Some(local) = named.pop() {
        note(Operand::Copy(local), Use::Other, uses);
    }
}

fn note(operand: Operand, kind: Use, uses: &mut Vec<Use>)
    requires { IsAllowed (below (length uses.old)) (operand_of operand) }
    ensures { length uses.new ≡ length uses.old }
{
    if let Operand::Copy(local) = operand
        && uses[local as usize] != Use::Other
    {
        uses[local as usize] = kind;
    }
}
