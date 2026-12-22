// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method of a trait assumes that its impl's header is well formed, since each use of the impl shows that.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasOrigin };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Serves };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::{Known, Scope};
use crate::ids::OriginId;
use crate::regions::Relations;
use crate::signature::{assume, assume_origin};
use base::ItemId;
use limits::UNREMEMBERED_NODES;
use types::{Head, Item, ItemKind, Items, Lifetime, Outlives, Owner, Table, Ty};
use walk::Seen;

/// The impl that a function is in, if it is generic.
pub fn impl_around<'a>(items: Known<'a>, function: ItemId) -> Option<&'a Item> {
    if let ItemKind::Function(signature) = items.find(function)?.kind()
        && let Owner::Impl(owner) = signature.owner()
        && let Some(item) = items.find(owner)
        && !(item.generics().lifetimes().is_empty() && item.generics().parameters().is_empty())
    {
        return Some(item);
    }
    None
}

pub fn assume_impl_header(relations: &mut Relations, scope: &Scope<'_>, around: Option<&Item>)
    requires { Serves scope.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let Some(item) = around else {
        return;
    };
    let ItemKind::Impl(it) = item.kind() else {
        return;
    };
    let Some(header) = it.implements() else {
        return;
    };
    let Some(implied) = implied_by(scope.items.items(), item.table(), header) else {
        return relations.tables.refuse();
    };
    for &bound in implied.as_slice() {
        assume_implied(relations, scope, item.table(), bound);
    }
}

#[derive(Clone, Copy)]
enum Longer {
    Lifetime(Lifetime),
    Parameter(u32),
    /// An associated type, in the impl's table.
    Associated(Ty),
}

/// The first outlives the second.
type Implied = (Longer, Lifetime);

/// `None` if the header is ill formed. No entry has tested the impl, unless the body names it.
fn implied_by(items: &Items, table: &Table, header: Ty) -> Option<Vec<Implied>> {
    let mut found = Vec::new();
    for part in parts_of(items, table, header, true)?.as_slice() {
        add_outermost(items, table, part, &mut found)?;
    }
    Some(found)
}

fn add_outermost(
    items: &Items,
    table: &Table,
    part: &Part<'_>,
    found: &mut Vec<Implied>,
) -> Option<()> {
    match (part.head, part.lifetimes, part.children) {
        (Head::Reference(_), &[shorter], &[pointee]) => add_type(
            items, table, pointee, shorter, found,
        ),
        (Head::Reference(_), ..) => None,
        // A function's own types aren't among these, and their bounds aren't assumed.
        (Head::Named(id), ..) if let Some(item) = items.find(id) => {
            for &bound in item.generics().outlives() {
                add_declared(
                    items,
                    item,
                    bound,
                    table,
                    part.lifetimes,
                    part.children,
                    found,
                )?;
            }
            Some(())
        }
        _ => Some(()),
    }
}

/// One of an item's bounds, at these arguments.
fn add_declared(
    items: &Items,
    item: &Item,
    bound: Outlives,
    table: &Table,
    lifetimes: &[Lifetime],
    arguments: &[Ty],
    found: &mut Vec<Implied>,
) -> Option<()> {
    match bound {
        Outlives::Lifetime {
            longer: Lifetime::Declared(first),
            shorter: Lifetime::Declared(second),
        } => {
            let longer = *lifetimes.get(first as usize)?;
            found.push((Longer::Lifetime(longer), *lifetimes.get(second as usize)?));
            Some(())
        }
        Outlives::Type(ty, _) if !item.table().has(ty) => None,
        Outlives::Type(ty, Lifetime::Declared(index))
            if let Head::Parameter(parameter) = item.table().head_at(ty) => {
            let longer = *arguments.get(parameter as usize)?;
            add_type(items, table, longer, *lifetimes.get(index as usize)?, found)
        }
        Outlives::Type(ty, Lifetime::Static)
            if let Head::Parameter(parameter) = item.table().head_at(ty) => {
            let longer = *arguments.get(parameter as usize)?;
            add_type(items, table, longer, Lifetime::Static, found)
        }
        _ => Some(()),
    }
}

/// What an inner reference points to outlives that reference, so its bounds follow by a chain.
fn add_type(
    items: &Items,
    table: &Table,
    longer: Ty,
    shorter: Lifetime,
    found: &mut Vec<Implied>,
) -> Option<()> {
    for part in parts_of(items, table, longer, false)?.as_slice() {
        for &lifetime in part.lifetimes {
            found.push((Longer::Lifetime(lifetime), shorter));
        }
        match part.head {
            Head::Parameter(index) => found.push((Longer::Parameter(index), shorter)),
            Head::Part(_) => found.push((Longer::Associated(part.ty), shorter)),
            _ => {}
        }
    }
    Some(())
}

#[derive(Clone, Copy)]
struct Part<'a> {
    ty: Ty,
    head: Head,
    lifetimes: &'a [Lifetime],
    children: &'a [Ty],
}

/// An associated type may ignore its lifetimes and its parts, so it has none here.
fn part_at(table: &Table, ty: Ty) -> Part<'_>
    requires { Has table.now ty }
{
    let head = table.head_at(ty);
    let (lifetimes, children): (&[Lifetime], &[Ty]) = match head {
        Head::Part(_) => (&[], &[]),
        _ => (table.lifetimes_at(ty), table.children_at(ty)),
    };
    Part {
        ty,
        head,
        lifetimes,
        children,
    }
}

/// The type and its parts, but for witnesses. Without `wants_all`, it stops at a reference, and leaves out a
/// type that may outlive its arguments.
fn parts_of<'a>(
    items: &Items,
    table: &'a Table,
    whole: Ty,
    wants_all: bool,
) -> Option<Vec<Part<'a>>> {
    let (mut found, mut seen) = (Vec::with_capacity(limits::USUAL_FRAMES), Seen::new());
    let mut pending = Vec::with_capacity(limits::USUAL_FRAMES);
    pending.push(whole);
    while let Some(ty) = pending.pop() {
        if !table.has(ty) {
            return None;
        }
        let part = part_at(table, ty);
        if !is_witness(part.head)
            && (wants_all || !may_outlive_arguments(items, part.head))
            && !is_among_first(&found, ty)
            && seen.is_new(ty.index())
        {
            found.push(part);
            if wants_all || !is_named_reference(part) {
                pending.extend_from_slice(part.children);
            }
        }
    }
    Some(found)
}

/// Of those that `Seen` doesn't remember.
fn is_among_first(found: &[Part<'_>], ty: Ty) -> bool {
    let mut first = found.iter().take(UNREMEMBERED_NODES as usize);
    first.any(|it| it.ty == ty)
}

fn is_named_reference(part: Part<'_>) -> bool {
    matches!(
        (part.head, part.lifetimes),
        (
            Head::Reference(_),
            &[Lifetime::Declared(_) | Lifetime::Static]
        )
    )
}

/// A returned `impl Trait + 'a` may, and so may a function's own types, which are its closures and `async` blocks.
fn may_outlive_arguments(items: &Items, head: Head) -> bool {
    let Head::Named(id) = head else {
        return false;
    };
    let Some(item) = items.find(id) else {
        return true;
    };
    matches!(item.kind(), ItemKind::Type(definition) if definition.promised().is_some())
}

fn is_witness(head: Head) -> bool {
    matches!(head, Head::Impl(_) | Head::BuiltIn(_) | Head::DynTable | Head::Apply(_))
}

fn assume_implied(relations: &mut Relations, scope: &Scope<'_>, of_impl: &Table, bound: Implied)
    requires { Serves scope.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let Some(shorter) = origin_of(relations, bound.1) else {
        return;
    };
    let arguments = relations.tables.own().arguments;
    match bound.0 {
        Longer::Lifetime(lifetime) => {
            if let Some(longer) = origin_of(relations, lifetime) {
                assume_origin(relations, longer, shorter);
            }
        }
        Longer::Parameter(index) if index < arguments.len() => {
            let longer = relations.argument_regions(arguments.at(index));
            assume(relations, longer, shorter);
        }
        Longer::Parameter(_) => relations.tables.refuse(),
        Longer::Associated(ty) => assume_associated(relations, scope, of_impl, ty, shorter),
    }
}

/// Only if the body names that type, and it is a witness parameter's.
fn assume_associated(
    relations: &mut Relations,
    scope: &Scope<'_>,
    of_impl: &Table,
    written: Ty,
    shorter: OriginId,
)
    requires serves { Serves scope.now relations.old.tables }
    requires shorter { HasOrigin relations.old.tables shorter }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if let Some(ty) = find_same_part(of_impl, written, scope.table)
        && scope.table.has(ty)
    {
        let own = relations.tables.own();
        let longer = relations.regions_of(scope, scope.home(), ty, &own);
        assume(relations, longer, shorter);
    }
}

fn find_same_part(of_impl: &Table, written: Ty, of_body: &Table) -> Option<Ty> {
    let wanted = path_of(of_impl, written)?;
    for index in 0..of_body.len() {
        let ty = Ty::from_index(index);
        if matches!(path_of(of_body, ty), Some(path) if path == wanted) {
            return Some(ty);
        }
    }
    None
}

/// The index of each part on the way to a parameter, and then the parameter's.
fn path_of(table: &Table, mut ty: Ty) -> Option<Vec<u32>> {
    let mut path = Vec::new();
    while table.has(ty) && table.lifetimes_at(ty).is_empty() {
        match (table.head_at(ty), table.children_at(ty)) {
            (Head::Part(index), &[whole]) => {
                path.push(index);
                ty = whole;
            }
            (Head::Parameter(index), _) => {
                path.push(index);
                return Some(path);
            }
            _ => return None,
        }
    }
    None
}

/// A function's lifetimes start with those of its impl. One under a `for<..>` has no origin.
fn origin_of(relations: &mut Relations, lifetime: Lifetime) -> Option<OriginId>
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IfSome result (HasOrigin relations.new.tables) }
{
    let own = relations.tables.own().lifetimes;
    match lifetime {
        Lifetime::Static => Some(relations.tables.static_origin()),
        Lifetime::Declared(index) => Some(relations.origin_at(own, index)),
        _ => None,
    }
}
