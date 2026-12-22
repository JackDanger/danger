// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type of a `for<'x>` bound is a different type at each `'x`. So a header has to name
//! those lifetimes ([`Table::taken_at`]), or the type could turn any borrow into any other. For now,
//! only a bound may have such a type.

ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes, IsClosed, Knows };
ghost { from Rattle.types.specs.Known use IsIn, IsTrait };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::assumed::bounds_without_witness;
use crate::bounds::trait_in;
use crate::impls::implemented;
use base::{ItemId, SmallVec};
use types::{
    Head, Item, ItemKind, Items, LangItem, Lifetime, Outlives, Parameter, Part, Table, Ty,
};
use walk::Members;

pub fn check_binders(items: &Items, item: &Item) -> Result<(), Error>
    requires { IsIn items.now item.now }
{
    for parameter in item.generics().parameters() {
        if let Parameter::Witness(bound) = parameter {
            check_bound(items, item.table(), *bound)?;
        }
    }
    if let ItemKind::Trait(it) = item.kind() {
        for part in it.parts() {
            if let Part::Witness(bound) = part {
                check_bound(items, item.table(), *bound)?;
            }
        }
    }

    check_depths(item)?;
    check_projections(items, item)
}

fn check_bound(items: &Items, table: &Table, bound: Ty) -> Result<(), Error>
    requires has { Has table.now bound }
    requires known { IsClosed items.now × Knows items.now table.now }
{
    if table.taken_at(bound) > 0 && leads_to_family(items, table, bound) {
        return Err(Error::HigherRankedFamily);
    }
    Ok(())
}

/// It skips a part that is fixed to another witness, since its types are then that one's.
fn leads_to_family(items: &Items, table: &Table, bound: Ty) -> bool {
    // Each is a trait, and a bound in its table.
    let (mut reached, mut members) = (Vec::new(), Members::new());
    if has_own_family(items, table, bound, &mut reached, &mut members) {
        return true;
    }
    let mut next = 0;
    while let Some(&(owner, inner)) = reached.get(next) {
        let Some(item) = items.find(owner) else {
            return true;
        };
        if has_own_family(items, item.own_table(), inner, &mut reached, &mut members) {
            return true;
        }
        next += 1;
    }
    false
}

fn has_own_family(
    items: &Items,
    table: &Table,
    bound: Ty,
    reached: &mut Vec<(ItemId, Ty)>,
    members: &mut Members<(ItemId, Ty)>,
) -> bool {
    if table.has(bound)
        && let Some(id) = trait_in(table.head_at(bound))
        && let Some(item) = items.find(id)
        && let ItemKind::Trait(declared) = item.kind()
        && !declared.has_family()
    {
        for (index, part) in declared.parts().iter().enumerate() {
            if let &Part::Witness(inner) = part
                && !fixes_witness(table, bound, index)
                && !members.contains(reached.as_slice(), (id, inner))
            {
                reached.push((id, inner));
            }
        }
        return false;
    }
    true
}

fn fixes_witness(table: &Table, bound: Ty, index: usize) -> bool
    requires { Has table.now bound }
{
    for &child in table.children_at(bound) {
        if matches!(table.head_at(child), Head::Binding(it) if it as usize == index)
            && let Some(&value) = table.children_at(child).first()
            && !matches!(table.head_at(value), Head::Binding(_))
        {
            return true;
        }
    }
    false
}

/// More binders than any type has around it.
const UNBOUND: u32 = u32::MAX;

/// Each lifetime in a type has to be declared or under its binder, or it would be a new lifetime at
/// each use.
fn check_depths(item: &Item) -> Result<(), Error>
    requires { HasItsTypes item.now }
{
    // It has a count for each type up to the last that needs a binder.
    let (table, mut missing) = (item.table(), SmallVec::new());
    for index in 0..table.len() {
        let count = binders_missing(table, Ty::from_index(index), missing.as_slice());
        if count > 0 {
            while missing.len() < index as usize {
                missing.push(0);
            }
            missing.push(count);
        }
    }
    if missing.is_empty() {
        return Ok(());
    }

    for &root in outermost_types(item).as_slice() {
        match count_at(missing.as_slice(), root) {
            0 => {}
            UNBOUND => return Err(Error::UndecidedLifetime),
            _ => return Err(Error::HigherRankedProjection),
        }
    }

    // The `T` of `T: 'a` may be under a `for<..>` that isn't in the table.
    let bounds = item.generics().outlives();
    for position in 0..bounds.len() {
        if matches!(bounds[position], Outlives::Type(ty, _) if count_at(missing.as_slice(), ty) == UNBOUND)
        {
            return Err(Error::UndecidedLifetime);
        }
    }
    Ok(())
}

/// How many binders a type needs around it, given the counts of the types before it. A witness that
/// is an argument needs none, since its bound decides its lifetimes.
fn binders_missing(table: &Table, ty: Ty, earlier: &[u32]) -> u32
    requires { Has table.now ty }
{
    let (head, mut binders) = (table.head_at(ty), 0u32);
    for &lifetime in table.lifetimes_at(ty) {
        binders = binders.max(binders_for(lifetime));
    }

    let mut is_projected = matches!(head, Head::Part(_) | Head::Apply(_));
    for &child in table.children_at(ty) {
        if is_projected || !matches!(table.head_at(child), Head::Impl(_) | Head::BuiltIn(_)) {
            binders = binders.max(count_at(earlier, child));
        }
        is_projected = false;
    }
    match head {
        // Such a binder, as a function's own type is, has no lifetime to give.
        Head::Function { binds: 0, .. } | Head::Bound { binds: 0, .. } if binders == 1 => UNBOUND,
        _ if binders == UNBOUND => UNBOUND,
        _ => binders.saturating_sub(head.binds_lifetimes() as u32),
    }
}

fn binders_for(lifetime: Lifetime) -> u32 {
    match lifetime {
        Lifetime::Static | Lifetime::Declared(_) => 0,
        Lifetime::HigherRanked { depth, .. } => depth.saturating_add(1),
        Lifetime::Inferred | Lifetime::InferredTogether(_) => UNBOUND,
    }
}

fn count_at(counts: &[u32], ty: Ty) -> u32 {
    counts.get(ty.index() as usize).copied().unwrap_or(0)
}

/// Each associated type of a `for<..>` bound has to name its lifetimes, and to be in a trait bound.
fn check_projections(items: &Items, item: &Item) -> Result<(), Error>
    requires { IsIn items.now item.now }
{
    // For each type up to the last that has such a type in it, whether it has one.
    let mut depends = SmallVec::new();
    for index in 0..item.table().len() {
        if has_bound_projection(items, item, Ty::from_index(index), depends.as_slice())? {
            while depends.len() < index as usize {
                depends.push(false);
            }
            depends.push(true);
        }
    }
    if depends.is_empty() {
        return Ok(());
    }

    let mut outside = types_outside_bounds(item);
    for outlives in item.generics().outlives() {
        if let Outlives::Type(ty, _) = outlives {
            outside.push(*ty);
        }
    }
    for &ty in outside.as_slice() {
        if is_marked(depends.as_slice(), ty) {
            return Err(Error::HigherRankedProjection);
        }
    }
    Ok(())
}

/// `earlier` has the answers for the types before this one.
fn has_bound_projection(items: &Items, item: &Item, ty: Ty, earlier: &[bool]) -> Result<bool, Error>
    requires item { IsIn items.now item.now }
    requires has { Has item.now.table ty }
{
    let mut has_one = is_bound_projection(items, item, ty)?;
    let children = item.table().children_at(ty);
    for position in 0..children.len() {
        if is_marked(earlier, children[position]) {
            if is_in_signature(items, item.table().head_at(ty), position) {
                return Err(Error::HigherRankedProjection);
            }
            has_one = true;
        }
    }
    Ok(has_one)
}

/// Whether the child at this position mustn't have such a type. Once its value is known, nothing says
/// which of its lifetimes a signature around it binds.
fn is_in_signature(items: &Items, head: Head, position: usize) -> bool {
    match head {
        Head::Function { .. } | Head::Dyn => true,
        Head::Bound {
            binds,
            trait_id,
            ..
        } => binds > 0 && position > 0 && is_callable(items, trait_id),
        _ => false,
    }
}

fn is_callable(items: &Items, trait_id: ItemId) -> bool {
    let id = Some(trait_id);
    id == items.lang(LangItem::Fn)
        || id == items.lang(LangItem::FnMut)
        || id == items.lang(LangItem::FnOnce)
}

fn is_marked(depends: &[bool], ty: Ty) -> bool {
    matches!(depends.get(ty.index() as usize), Some(true))
}

/// It leaves out the `T` of `T: 'a`, since an inferred one may come from inside a binder.
fn outermost_types(item: &Item) -> SmallVec<Ty>
    requires { HasItsTypes item.now }
{
    let mut found = types_outside_bounds(item);
    found.extend_from_slice(bounds_without_witness(item).as_slice());
    for parameter in item.generics().parameters() {
        if let Parameter::Witness(bound) = parameter {
            found.push(*bound);
        }
    }
    if let Some(ty) = item.ty() {
        found.push(ty);
    }
    found
}

/// It leaves out a function's type, which `is_in_signature` covers.
fn types_outside_bounds(item: &Item) -> SmallVec<Ty> {
    let mut found = SmallVec::new();
    for (_, default) in item.generics().defaults() {
        found.push(*default);
    }

    match item.kind() {
        ItemKind::Type(it) => {
            for variant in it.variants() {
                for field in variant.fields() {
                    found.push(field.ty());
                }
            }
        }
        ItemKind::Impl(it) => {
            found.push(it.self_ty());
            if let Some(header) = it.implements() {
                found.push(header);
            }
        }
        ItemKind::Alias(ty)
        | ItemKind::Const(ty)
        | ItemKind::Static(ty)
        | ItemKind::ThreadLocal(ty) => found.push(*ty),
        ItemKind::Trait(_) | ItemKind::Function(_) => {}
    }
    found
}

/// It is an error if the type doesn't name the lifetimes that it is at.
fn is_bound_projection(items: &Items, item: &Item, ty: Ty) -> Result<bool, Error>
    requires item { IsIn items.now item.now }
    requires has { Has item.now.table ty }
{
    if let Head::Part(index) = item.table().head_at(ty)
        && let Some(&witness) = item.table().children_at(ty).first()
        && let Some(shown) = shown_by(items, item, witness)
        && (shown.is_under_binder || shown.taken > 0)
        && let Some(Part::Type(_)) = items
            .known_trait(shown.trait_id)
            .parts()
            .get(index as usize)
    {
        if !shown.is_named_by(named_count(item.table(), ty)) {
            return Err(Error::HigherRankedProjection);
        }
        return Ok(true);
    }
    Ok(false)
}

/// What a witness shows.
#[derive(Clone, Copy)]
struct Shown {
    trait_id: ItemId,
    /// How many lifetimes its own `for<..>` takes.
    taken: u32,
    /// Whether it is a part of a witness that takes any.
    is_under_binder: bool,
    /// Whether each part on the way names those.
    is_named: bool,
}

impl Shown {
    /// For a part that is taken from this witness at so many lifetimes.
    fn is_named_by(self, count: usize) -> bool {
        self.is_named && (self.taken == 0 || count == self.taken as usize)
    }
}

/// An `Apply`'s lifetimes are its family's.
fn named_count(table: &Table, part: Ty) -> usize
    requires { Has table.now part }
{
    match table.head_at(part) {
        Head::Part(_) => table.lifetimes_at(part).len(),
        _ => 0,
    }
}

fn shown_by(items: &Items, item: &Item, witness: Ty) -> Option<Shown>
    requires item { IsIn items.now item.now }
    requires has { Has item.now.table witness }
    ensures { IfSome result (λ it. IsTrait items.now it.trait_id) }
{
    let (mut start, mut route) = (witness, SmallVec::new());
    while let Head::Part(index) | Head::Apply(index) = item.table().head_at(start) {
        route.push((index, named_count(item.table(), start)));
        start = *item.table().children_at(start).first()?;
    }

    let mut shown = shown_by_root(items, item, start)?;
    while let Some((part, count)) = route.pop() {
        shown = shown_by_part(items, shown, part, count)?;
    }
    Some(shown)
}

fn shown_by_root(items: &Items, item: &Item, witness: Ty) -> Option<Shown>
    requires item { IsIn items.now item.now }
    requires has { Has item.now.table witness }
    ensures { IfSome result (λ it. IsTrait items.now it.trait_id) }
{
    let table = item.table();
    let (trait_id, taken) = match table.head_at(witness) {
        Head::Parameter(index) => match item.generics().parameters().get(index as usize)? {
            Parameter::Witness(bound) => (trait_in(table.head_at(*bound))?, table.taken_at(*bound)),
            _ => return None,
        },
        Head::Impl(id) => (implemented(items.find_known(id)?)?.0, 0),
        _ => return None,
    };
    Some(Shown {
        trait_id,
        taken,
        is_under_binder: false,
        is_named: true,
    })
}

/// The part names `count` lifetimes.
fn shown_by_part(items: &Items, owner: Shown, index: u32, count: usize) -> Option<Shown>
    requires { IsTrait items.now owner.trait_id }
    ensures { IfSome result (λ it. IsTrait items.now it.trait_id) }
{
    let (table, parts) = (
        items.known(owner.trait_id).table(),
        items.known_trait(owner.trait_id).parts(),
    );
    let (trait_id, taken) = match parts.get(index as usize)? {
        Part::Witness(bound) => (trait_in(table.head_at(*bound))?, table.taken_at(*bound)),
        Part::Family(id) => (*id, 0),
        Part::Type(_) => return None,
    };
    Some(Shown {
        trait_id,
        taken,
        is_under_binder: owner.is_under_binder || owner.taken > 0,
        is_named: owner.is_named_by(count),
    })
}
