// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the bounds that a closure has from its function, but whose methods it never needs.
//!
//! Its contracts leave those methods out, so it can outlive them. Missing a use could only fail a proof.

use crate::generated::SolvedItem;
use base::ItemId;
use body::{Callee, Point, Ranged, Rvalue, Statement, Variable};
use elaborate::Elaborated;
use statements::Summaries;
use types::{Head, Item, ItemKind, Parameter, Table, Ty};

/// What a closure's code may call.
#[derive(Clone, Copy, PartialEq)]
enum Use {
    /// The methods of the witness that is this parameter.
    Bound(u32),
    /// The same witness, as a callee's argument. That may need the tokens of the types that its bound fixes.
    Passed(u32),
    /// The token of the type that is this parameter.
    Type(u32),
    Closure(ItemId),
}

/// A returned closure keeps them all, as other crates don't see its body.
#[never_panics]
pub(super) fn note_unused_bounds(
    items: &types::Items,
    solved: &SolvedItem<'_>,
    summaries: &mut Summaries,
) {
    let owners = closures_of_items(solved.item);
    let mut uses = Vec::new();
    for ((id, _), &body) in solved.item.bodies().iter().zip(solved.ranged.iter()) {
        if let Some(closure) = closure_of(&owners, *id) {
            for used in uses_in(body, &owners) {
                add(&mut uses, closure, used);
            }
        }
    }
    pass_on_uses(&mut uses);

    for item in solved.item.items() {
        if let (ItemKind::Function(_), Some(closure)) = (
            item.kind(),
            closure_of(&owners, item.id()),
        )
            && !super::is_returned(items, closure)
        {
            summaries.insert_unused_bounds(item.id(), unused_by(item, closure, &uses));
        }
    }
}

/// Each impl and function that belongs to a closure, with that closure. An impl for a pointer to a `dyn` has
/// no struct, and stands for one itself.
#[never_panics]
pub(super) fn closures_of_items(elaborated: &Elaborated) -> Vec<(ItemId, ItemId)> {
    let mut owners = Vec::new();
    for closure in elaborated.items() {
        if closure.is_dyn_call() {
            owners.push((closure.id(), closure.id()));
        }
        if closure.is_dyn_call() || elaborated.closures().iter().any(|it| it.0 == closure.id()) {
            let prefix = format!("{}::", closure.path().as_str());
            for item in elaborated.items() {
                if item.path().as_str().starts_with(&prefix) {
                    owners.push((item.id(), closure.id()));
                }
            }
        }
    }
    owners
}

#[never_panics]
pub(super) fn closure_of(owners: &[(ItemId, ItemId)], item: ItemId) -> Option<ItemId> {
    Some(owners.iter().find(|it| it.0 == item)?.1)
}

#[never_panics]
fn uses_in(body: Ranged<'_>, owners: &[(ItemId, ItemId)]) -> Vec<Use> {
    let (mut uses, mut terms) = (Vec::new(), witnesses_of_statements(body));
    for callee in body.callees() {
        match *callee {
            Callee::Function(id, _) if let Some(closure) = closure_of(owners, id) => {
                uses.push(Use::Closure(closure))
            }
            Callee::Function(_, arguments) | Callee::DynMethod { arguments, .. } => {
                terms.extend_from_slice(body.terms(arguments))
            }
            Callee::Method {
                witness,
                arguments,
                ..
            } => {
                match parameter_at(body.table(), witness) {
                    Some(index) => uses.push(Use::Bound(index)),
                    None => terms.push(witness),
                }
                terms.extend_from_slice(body.terms(arguments));
            }
            Callee::Indirect(pointer) => add_signature(
                body, pointer, owners, &mut terms, &mut uses,
            ),
        }
    }
    add_terms(body.table(), terms, owners, &mut uses);
    uses
}

#[never_panics]
fn parameter_at(table: &Table, ty: Ty) -> Option<u32> {
    if table.has(ty)
        && let Head::Parameter(index) = table.head_at(ty)
    {
        return Some(index);
    }
    None
}

/// A call through a pointer needs the types in its signature to live.
#[never_panics]
fn add_signature(
    body: Ranged<'_>,
    pointer: Variable,
    owners: &[(ItemId, ItemId)],
    terms: &mut Vec<Ty>,
    uses: &mut Vec<Use>,
) {
    if pointer.index() < body.variable_count() {
        add_types(
            body.table(),
            body.declaration(pointer).ty,
            owners,
            terms,
            uses,
        );
    }
}

/// Those that no callee has.
#[never_panics]
fn witnesses_of_statements(body: Ranged<'_>) -> Vec<Ty> {
    let mut witnesses = Vec::new();
    for index in 0..body.body().end().index() {
        match *body.statement(Point::from_index(index)) {
            Statement::Drop(_, witness)
            | Statement::Replace(_, _, witness)
            | Statement::Assign(_, Rvalue::ToTable(witness, _)) => witnesses.push(witness),
            Statement::Await(it, _) => witnesses.push(it.witness),
            _ => {}
        }
    }
    witnesses
}

/// A named type calls nothing, though its arguments may be witnesses.
#[never_panics]
fn add_terms(
    table: &Table,
    mut pending: Vec<Ty>,
    owners: &[(ItemId, ItemId)],
    uses: &mut Vec<Use>,
) {
    let mut seen = vec![false; table.len() as usize];
    while let Some(ty) = pending.pop() {
        match seen.get_mut(ty.index() as usize) {
            Some(is_seen) if !*is_seen && table.has(ty) => *is_seen = true,
            _ => continue,
        }
        match table.head_at(ty) {
            Head::Parameter(index) => uses.extend_from_slice(&[
                Use::Bound(index),
                Use::Passed(index),
            ]),
            Head::Impl(id) if let Some(closure) = closure_of(owners, id) => {
                uses.push(Use::Closure(closure))
            }
            Head::Named(_) => add_types(table, ty, owners, &mut pending, uses),
            _ => pending.extend_from_slice(table.children_at(ty)),
        }
    }
}

/// A closure's arguments are its function's parameters, and then the types of its captures.
#[never_panics]
fn push_captures(table: &Table, closure: Ty, types: &mut Vec<Ty>) {
    if !table.has(closure) {
        return;
    }
    let mut index = 0u32;
    for &argument in table.children_at(closure) {
        if table.has(argument) && table.head_at(argument) != Head::Parameter(index) {
            types.push(argument);
        }
        index = index.saturating_add(1);
    }
}

/// The variables in a named type. An associated type counts as its bound.
#[never_panics]
fn add_types(
    table: &Table,
    named: Ty,
    owners: &[(ItemId, ItemId)],
    terms: &mut Vec<Ty>,
    uses: &mut Vec<Use>,
) {
    let (mut seen, mut pending) = (vec![false; table.len() as usize], vec![named]);
    while let Some(ty) = pending.pop() {
        match seen.get_mut(ty.index() as usize) {
            Some(is_seen) if !*is_seen && table.has(ty) => *is_seen = true,
            _ => continue,
        }
        match table.head_at(ty) {
            Head::Parameter(index) => uses.push(Use::Type(index)),
            Head::Part(_) | Head::Apply(_) => terms.push(ty),
            Head::Named(id) if owners.iter().any(|it| it.1 == id) => {
                push_captures(table, ty, &mut pending)
            }
            _ => pending.extend_from_slice(table.children_at(ty)),
        }
    }
}

#[never_panics]
fn add(uses: &mut Vec<(ItemId, Use)>, closure: ItemId, used: Use) {
    if !uses.contains(&(closure, used)) {
        uses.push((closure, used));
    }
}

/// A closure needs the bounds of those that it calls.
#[never_panics]
fn pass_on_uses(uses: &mut Vec<(ItemId, Use)>) {
    let (direct, mut next) = (uses.clone(), 0usize);
    while let Some((inner, used)) = uses.get(next).copied() {
        for &(outer, called) in &direct {
            if !matches!(used, Use::Closure(_)) && called == Use::Closure(inner) {
                add(uses, outer, used);
            }
        }
        next = next.saturating_add(1);
    }
}

/// The `T` of each `I: Iterator<Item = T>` that the closure passes on.
#[never_panics]
fn fixed_by_passed(function: &Item, closure: ItemId, uses: &[(ItemId, Use)]) -> Vec<Use> {
    let (table, mut found, mut index) = (function.table(), Vec::new(), 0u32);
    for parameter in function.generics().parameters() {
        if let Parameter::Witness(bound) = *parameter
            && uses.contains(&(closure, Use::Passed(index)))
            && table.has(bound)
        {
            for &part in table.children_at(bound) {
                if table.has(part) && matches!(table.head_at(part), Head::Binding(_)) {
                    add_types(table, part, &[], &mut Vec::new(), &mut found);
                }
            }
        }
        index = index.saturating_add(1);
    }
    found
}

#[never_panics]
fn unused_by(function: &Item, closure: ItemId, uses: &[(ItemId, Use)]) -> Vec<u32> {
    let (fixed, mut unused, mut index) = (
        fixed_by_passed(function, closure, uses),
        Vec::new(),
        0u32,
    );
    for parameter in function.generics().parameters() {
        if (matches!(parameter, Parameter::Witness(_))
            || !uses.contains(&(closure, Use::Type(index))) && !fixed.contains(&Use::Type(index)))
            && !uses.contains(&(closure, Use::Bound(index)))
        {
            unused.push(index);
        }
        index = index.saturating_add(1);
    }
    unused
}
