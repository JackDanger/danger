// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A member's `for<..>` bounds range no further than those that its trait declares.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasOrigin };

use crate::context::Scope;
use crate::ids::{OriginId, key};
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::{Region, Relations};
use base::ItemId;
use body::Ranged;
use limits::TUPLE_WIDTH;
use types::{
    Family, Head, Item, ItemKind, Items, LangItem, Lifetime, Outlives, Owner, Parameter, Table, Ty,
    Variance,
};

/// What outlives each lifetime that one of the member's own witnesses binds.
#[derive(Clone, Copy)]
pub struct Limit {
    witness: usize,
    longer: Longer,
}

#[derive(Clone, Copy)]
enum Longer {
    Type(usize),
    /// This many of the member's lifetimes, from the first.
    Lifetimes(usize),
    /// One of the declaration's own lifetimes, which the impl may not have.
    Unknown,
    /// The others that it binds.
    Bound,
}

/// A member of an impl, beside its declaration.
#[derive(Clone, Copy)]
pub struct Member<'a> {
    pub of_impl: &'a Item,
    pub of_trait: &'a Item,
    pub declared: &'a Item,
}

/// Those of the function that the bodies come from. Nearly every one has none.
pub fn limits_of(items: &Items, bodies: &[(ItemId, Ranged<'_>)]) -> Vec<Limit> {
    if !bodies.is_empty()
        && let Some(member) = as_member(items, bodies[0].0)
    {
        return limits_in(items, member);
    }
    Vec::new()
}

fn as_member(items: &Items, id: ItemId) -> Option<Member<'_>> {
    let method = items.find(id)?;
    if let ItemKind::Function(signature) = method.kind()
        && let Owner::Impl(owner) = signature.owner()
        && method.generics().parameters().len() > method.generics().inherited() as usize
    {
        let of_impl = items.find(owner)?;
        let of_trait = items.find(trait_of(of_impl)?)?;
        let declared = items.find(of_trait.id().child(method.name()))?;
        return Some(Member {
            of_impl,
            of_trait,
            declared,
        });
    }
    None
}

pub fn trait_of(item: &Item) -> Option<ItemId> {
    if let ItemKind::Impl(it) = item.kind()
        && let Some(bound) = it.implements()
        && item.table().has(bound)
        && let Head::Bound { trait_id, .. } = item.table().head_at(bound)
    {
        return Some(trait_id);
    }
    None
}

pub fn limits_in(items: &Items, member: Member<'_>) -> Vec<Limit> {
    let (generics, mut limits) = (member.declared.generics(), Vec::new());
    let parameters = generics.parameters();
    for index in generics.inherited() as usize..generics.parameter_count() as usize {
        if let &Parameter::Witness(bound) = &parameters[index] {
            for &applied in conditional_families(items, member, bound).as_slice() {
                add_limits(member, own_index(member, index), applied, &mut limits);
            }
        }
    }
    limits
}

/// Where the impl has one of the declaration's own parameters.
fn own_index(member: Member<'_>, index: usize) -> usize
    requires { (member.declared.now.generics.inherited ≤ index) × (index ≤ 4294967295) }
{
    let position = index - member.declared.generics().inherited() as usize;
    position + member.of_impl.generics().parameter_count() as usize
}

/// Those in a bound that may have a clause, and whose value the impl may know.
fn conditional_families(items: &Items, member: Member<'_>, bound: Ty) -> Vec<Ty> {
    let (table, mut found) = (member.declared.table(), Vec::new());
    for &ty in entries_in(table, &[bound]).as_slice() {
        if table.has(ty)
            && let Head::Apply(index) = table.head_at(ty)
            && let Some(&outer) = table.children_at(ty).first()
            && is_conditional(items, member, outer, index)
        {
            found.push(ty);
        }
    }
    found
}

fn is_conditional(items: &Items, member: Member<'_>, outer: Ty, index: u32) -> bool {
    let (table, generics) = (member.declared.table(), member.declared.generics());
    if table.has(outer)
        && let Head::Parameter(witness) = table.head_at(outer)
        && let Some(&Parameter::Witness(bound)) = generics.parameters().get(witness as usize)
        && table.has(bound)
        && let Head::Bound { trait_id, .. } = table.head_at(bound)
        && let Some(family) = items.family(trait_id, index)
    {
        return witness < generics.inherited() && has_clause(family);
    }
    true
}

/// A bound on the type itself, as in `type Of<'a>: 'a`, is no clause.
fn has_clause(family: Family<'_>) -> bool {
    for &bound in family.item().generics().outlives() {
        if !is_promise(family, bound) {
            return true;
        }
    }
    false
}

fn is_promise(family: Family<'_>, bound: Outlives) -> bool {
    match bound {
        Outlives::Type(ty, _) => family.item().table().has(ty) && family.promises(bound),
        _ => false,
    }
}

/// Any argument of the family may have to outlive any lifetime that is bound.
fn add_limits(member: Member<'_>, witness: usize, applied: Ty, limits: &mut Vec<Limit>) {
    let (table, mut all, mut bound) = (member.declared.table(), Vec::new(), Vec::new());
    for &ty in entries_in(table, &[applied]).as_slice() {
        if table.has(ty) {
            add_lifetimes(member, table.lifetimes_at(ty), &mut all, &mut bound);
            if let Head::Parameter(index) = table.head_at(ty)
                && index >= member.declared.generics().inherited()
            {
                all.push(Longer::Type(own_index(member, index as usize)));
            }
        }
    }
    if bound.is_empty() {
        return;
    } else if bound.len() > 1 {
        all.push(Longer::Bound);
    }

    let generics = member.of_impl.generics();
    all.push(Longer::Lifetimes(generics.lifetimes().len()));
    for index in 0..generics.parameters().len() {
        all.push(Longer::Type(index));
    }
    for &longer in all.as_slice() {
        limits.push(Limit { witness, longer });
    }
}

fn add_lifetimes(
    member: Member<'_>,
    lifetimes: &[Lifetime],
    all: &mut Vec<Longer>,
    bound: &mut Vec<Lifetime>,
) {
    let inherited = member.of_trait.generics().lifetimes().len();
    for &lifetime in lifetimes {
        match lifetime {
            Lifetime::Declared(index) if index as usize >= inherited => all.push(Longer::Unknown),
            Lifetime::HigherRanked { .. } if !bound.contains(&lifetime) => bound.push(lifetime),
            _ => {}
        }
    }
}

/// The types and each of their parts, once.
fn entries_in(table: &Table, types: &[Ty]) -> Vec<Ty> {
    let (mut found, mut pending) = (Vec::new(), types.to_vec());
    while let Some(ty) = pending.pop() {
        if table.has(ty) && !found.contains(&ty) {
            found.push(ty);
            pending.extend_from_slice(table.children_at(ty));
        }
    }
    found
}

/// For one use of the function's witness of `bound`, with these origins.
#[inline]
pub fn require_limits(
    relations: &mut Relations,
    scope: &Scope<'_>,
    bound: Ty,
    binder: IdRange<key::Origin>,
)
    requires { binder.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut index: usize = 0;
    while index < relations.limits.len() {
        let Limit { witness, longer } = relations.limits[index];
        index += 1;
        if is_witness_of(scope, witness, bound)
            && !only_takes_borrows(scope.items.items(), scope.table, bound)
        {
            require_limit(relations, longer, binder);
        }
    }
}

fn is_witness_of(scope: &Scope<'_>, parameter: usize, bound: Ty) -> bool {
    matches!(scope.generics.parameters().get(parameter), Some(&Parameter::Witness(it)) if it == bound)
}

/// Whether it is an `Fn` bound whose lifetimes each call could shorten.
fn only_takes_borrows(items: &Items, table: &Table, bound: Ty) -> bool {
    if table.has(bound)
        && let Head::Bound { trait_id, .. } = table.head_at(bound)
        && let Some(item) = items.find(trait_id)
        && matches!(
            item.lang(),
            Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce | LangItem::DynFnOnce)
        )
        && let &[function, arguments, output] = table.children_at(bound)
        && table.has(arguments)
        && table.head_at(arguments) == Head::Tuple
    {
        return !has_bound_lifetime(table, &[function, output])
            && can_shorten_fields(items, table, arguments);
    }
    false
}

fn can_shorten_fields(items: &Items, table: &Table, tuple: Ty) -> bool {
    let mut row = tuple;
    while table.has(row) {
        let fields = table.children_at(row);
        let (Some(flat), Some(&rest)) = (fields.get(..TUPLE_WIDTH), fields.get(TUPLE_WIDTH)) else {
            return can_shorten_all(items, table, fields);
        };
        if !can_shorten_all(items, table, flat) {
            return false;
        }
        row = rest;
    }
    false
}

fn can_shorten_all(items: &Items, table: &Table, types: &[Ty]) -> bool {
    for &ty in types {
        if !can_shorten(items, table, ty) {
            return false;
        }
    }
    true
}

fn can_shorten(items: &Items, table: &Table, ty: Ty) -> bool {
    if !table.has(ty) || has_bound_lifetime(table, table.children_at(ty)) {
        return false;
    }
    let count = table.lifetimes_at(ty).len();
    match table.head_at(ty) {
        Head::Reference(_) => true,
        Head::Named(id) => matches!(items.find(id), Some(item) if is_covariant(item, count)),
        _ => count == 0,
    }
}

/// In its first `count` arguments.
fn is_covariant(item: &Item, count: usize) -> bool {
    let ItemKind::Type(definition) = item.kind() else {
        return false;
    };
    for index in 0..count {
        if !matches!(definition.variances().get(index), Some(Variance::Covariant)) {
            return false;
        }
    }
    true
}

fn has_bound_lifetime(table: &Table, types: &[Ty]) -> bool {
    for &ty in entries_in(table, types).as_slice() {
        if table.has(ty)
            && table
                .lifetimes_at(ty)
                .iter()
                .any(|it| matches!(it, Lifetime::HigherRanked { .. }))
        {
            return true;
        }
    }
    false
}

fn require_limit(relations: &mut Relations, longer: Longer, binder: IdRange<key::Origin>)
    requires { binder.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for offset in 0..binder.len() {
        let shorter = binder.at(offset);
        match longer {
            Longer::Type(index) => type_outlives(relations, index, shorter),
            Longer::Lifetimes(count) => lifetimes_outlive(relations, count, shorter),
            Longer::Unknown => unknown_outlives(relations, shorter),
            Longer::Bound => origins_outlive(relations, binder, shorter),
        }
    }
}

fn type_outlives(relations: &mut Relations, index: usize, shorter: OriginId)
    requires { HasOrigin relations.old.tables shorter }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let arguments = relations.tables.own().arguments;
    if index < arguments.len() as usize {
        let regions = relations.argument_regions(arguments.at(index as u32));
        relations.outlive(regions, shorter);
    }
}

fn lifetimes_outlive(relations: &mut Relations, count: usize, shorter: OriginId)
    requires { HasOrigin relations.old.tables shorter }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let lifetimes = relations.tables.own().lifetimes;
    for offset in 0..lifetimes.len() {
        if (offset as usize) < count
            && let Region::Origin(longer) = relations.tables.region(lifetimes.at(offset))
        {
            relations.flow(longer, shorter);
        }
    }
}

fn unknown_outlives(relations: &mut Relations, shorter: OriginId)
    requires { HasOrigin relations.old.tables shorter }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let longer = relations.tables.add_origin(Holder::Caller);
    relations.flow(longer, shorter);
}

fn origins_outlive(relations: &mut Relations, longer: IdRange<key::Origin>, shorter: OriginId)
    requires longer { longer.end ≤ relations.old.tables.origins }
    requires shorter { HasOrigin relations.old.tables shorter }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for offset in 0..longer.len() {
        relations.flow(longer.at(offset), shorter);
    }
}
