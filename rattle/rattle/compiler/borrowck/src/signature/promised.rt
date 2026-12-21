// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Relates a returned `impl Trait` to its real type. With `+ 'a`, callers rely on that outliving `'a`.

ghost { from Rattle.body.specs.Ranges use IsInRange };
ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasOrigin };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Serves };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Error;
use crate::closures::PassedBounds;
use crate::context::{Context, Known, Scope};
use crate::ids::OriginId;
use crate::impls::instantiate_named;
use crate::range::IdRange;
use crate::regions::shapes::take_lifetimes;
use crate::regions::{Regions, Relations};
use crate::rules::or_any_value;
use crate::signature::unmet_bounds;
use crate::witnesses::instances::instance_of;
use base::ItemId;
use body::{Function, Ranged, Variable};
use known::Listing;
use types::{Head, In, Item, ItemKind, Lifetime, Table, Tested, Ty, View, lifetime_count};
use walk::Preorder;

/// The first local items are the types with their fields, and `hidden` is one of them. The first body is
/// their function's.
#[cold]
pub fn check_returned_outlives(
    tested: &mut Tested<'_>,
    local: &[Item],
    bodies: &[(ItemId, &Function)],
    hidden: ItemId,
    promised: Lifetime,
) -> Result<(), Error>
    requires { All (λ it. IsInRange it.1.now) bodies.now }
{
    let &(id, function) = bodies.first().ok_or(Error::IllFormed)?;
    if find_named(function.table(), function.result(), hidden).is_some() {
        return check_in_result(tested, local, bodies, hidden, promised);
    }

    // Callers reach one that is inside another only through that one's impl.
    for owner in tested.items().returned_impls(id) {
        if let Some(item) = tested.items().find(owner)
            && let ItemKind::Impl(it) = item.kind()
            && let Some(header) = it.implements()
            && let Some(inner) = find_named(item.table(), header, hidden)
        {
            return check_in_impl(tested, local, item, it.self_ty(), inner, promised);
        }
    }
    Err(Error::IllFormed)
}

fn check_in_impl(
    tested: &mut Tested<'_>,
    local: &[Item],
    item: &Item,
    outer: Ty,
    inner: Ty,
    promised: Lifetime,
) -> Result<(), Error> {
    let (table, generics) = (item.table(), item.generics());
    if !In::new(View::new(tested.items(), local), table, generics).is_scope() {
        return Err(Error::IllFormed);
    }
    let mut marks = tested.marks();
    let known = Known::of_table(tested, &mut marks, local, table).ok_or(Error::IllFormed)?;
    let scope = Scope::tested(known, table, generics);

    let mut relations = Relations::new();
    relations.unheld.is_tracked = true;
    relations.start(&scope);
    assume_signature(&mut relations, &scope, &[outer]);
    require_outlives(&mut relations, &scope, inner, promised).ok_or(Error::IllFormed)?;
    first_unmet(&mut relations, &scope)
}

fn check_in_result(
    tested: &mut Tested<'_>,
    local: &[Item],
    bodies: &[(ItemId, &Function)],
    hidden: ItemId,
    promised: Lifetime,
) -> Result<(), Error>
    requires { All (λ it. IsInRange it.1.now) bodies.now }
{
    let bodies = known::in_range(bodies).ok_or(Error::IllFormed)?;
    let real = local.first().ok_or(Error::IllFormed)?;
    let inherited = lifetime_count(real) as usize;
    let (mut marks, mut listing) = (tested.marks(), Listing::new());
    let known = Known::of_bodies(tested, &mut marks, &mut listing, local, inherited, &bodies).ok_or(
        Error::IllFormed,
    )?;
    if bodies.len() == 0 {
        return Err(Error::IllFormed);
    }
    let (id, function) = known.body_at(&bodies, inherited, 0);
    let closures = PassedBounds::new();
    let context = Context::new(known, id, function, &closures);

    let mut relations = Relations::new();
    relations.unheld.is_tracked = true;
    relations.start_body(&context.scope, context.chosen.parameters);
    assume_signature(&mut relations, &context.scope, &signature_types(function));

    let returned = find_named(context.table(), function.result(), hidden).ok_or(Error::IllFormed)?;
    require_outlives(&mut relations, &context.scope, returned, promised).ok_or(Error::IllFormed)?;
    first_unmet(&mut relations, &context.scope)
}

fn signature_types(function: Ranged<'_>) -> Vec<Ty> {
    let mut all = vec![function.result()];
    for index in 0..function.parameter_count() {
        if index < function.variable_count() {
            all.push(function.declaration(Variable::from_index(index)).ty);
        }
    }
    all
}

fn assume_signature(relations: &mut Relations, scope: &Scope<'_>, types: &[Ty])
    requires { Serves scope.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for index in 0..types.len() {
        let ty = types[index];
        if scope.table.has(ty) {
            relations.signature_type(scope, ty);
        }
    }
}

pub fn find_named(table: &Table, whole: Ty, id: ItemId) -> Option<Ty>
    ensures { IfSome result (Has table.now) }
{
    let mut pending = vec![whole];
    while let Some(ty) = pending.pop() {
        if !table.has(ty) {
            return None;
        } else if table.head_at(ty) == Head::Named(id) {
            return Some(ty);
        }
        pending.extend_from_slice(table.children_at(ty));
    }
    None
}

fn require_outlives(
    relations: &mut Relations,
    scope: &Scope<'_>,
    returned: Ty,
    promised: Lifetime,
) -> Option<()>
    requires { Serves scope.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if !scope.table.has(returned) {
        return None;
    }
    let Head::Named(id) = scope.table.head_at(returned) else {
        return None;
    };

    let real = scope.named(returned, id);
    let field = real.only_field()?;
    if !real.table().has(field) {
        return None;
    }
    let instance = instantiate_named(relations, scope, real, returned);
    let home = scope.home_of(real);
    let regions = relations.regions_of(scope, home, field, &instance);
    let shorter = origin_of(relations, promised)?;
    relations.outlive(regions, shorter);
    Some(())
}

/// The regions of the function's result, with each hidden type's replaced by its real type's.
#[cold]
pub fn real_result(relations: &mut Relations, context: &Context<'_>, declared: Regions) -> Regions
    requires serves { Serves context.now.scope relations.old.tables }
    requires ids { declared.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let (scope, output) = (&context.scope, context.function.result());
    let mut rest = or_any_value(relations, scope, output, declared);
    let (mut walk, mut real) = (Preorder::new(output), IdRange::empty());
    while let Some(ty) = walk.next() {
        let next = take_real(relations, scope, ty, &mut walk, &mut rest);
        real = relations.concat(real, next);
    }
    real
}

/// A witness has no regions, whatever is inside it.
fn is_around_hidden(scope: &Scope<'_>, ty: Ty) -> bool
    requires { Has scope.now.table.now ty }
{
    let items = scope.items.items();
    match scope.table.head_at(ty) {
        Head::Named(id) if items.is_returned(id) => false,
        Head::Impl(_) | Head::BuiltIn(_) => false,
        _ => items.names_returned(scope.table, ty),
    }
}

/// Takes a type's regions off the front, and for a hidden type gives the real type's. Of one that is around
/// a hidden type it takes only the lifetimes, and enters the parts.
fn take_real(
    relations: &mut Relations,
    scope: &Scope<'_>,
    ty: Ty,
    walk: &mut Preorder<Ty>,
    rest: &mut Regions,
) -> Regions
    requires serves { Serves scope.now relations.old.tables }
    requires ty { Has scope.now.table.now ty }
    requires walk { All (Has scope.now.table.now) walk.old }
    requires ids { rest.old.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures walk { All (Has scope.now.table.now) walk.new }
    ensures rest { rest.new.end ≡ rest.old.end }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    if is_around_hidden(scope, ty) {
        walk.enter(scope.table.children_at(ty));
        return take_lifetimes(relations, scope, ty, rest);
    }

    let shape = relations.shape(scope, ty);
    let own = relations.cut(rest, shape.len());
    match real_regions(relations, scope, ty, own) {
        Some(real) => real,
        None => own,
    }
}

/// It is `None` unless the type is a hidden one. To its own function, that has the real type as its one field.
fn real_regions(
    relations: &mut Relations,
    scope: &Scope<'_>,
    ty: Ty,
    whole: Regions,
) -> Option<Regions>
    requires serves { Serves scope.now relations.old.tables }
    requires ty { Has scope.now.table.now ty }
    requires ids { whole.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IfSome result (λ it. it.end ≤ relations.new.tables.regions) }
{
    let Head::Named(id) = scope.table.head_at(ty) else {
        return None;
    };
    let item = scope.named(ty, id);
    let field = item.only_field()?;
    if !scope.items.items().is_returned(id) || !item.table().has(field) {
        return None;
    }
    let instance = instance_of(relations, scope, item, ty, whole);
    Some(relations.regions_of(scope, scope.home_of(item), field, &instance))
}

/// The first origins are `'static` and the signature's lifetimes.
fn origin_of(relations: &Relations, lifetime: Lifetime) -> Option<OriginId>
    ensures { IfSome result (HasOrigin relations.now.tables) }
{
    let index = match lifetime {
        Lifetime::Static => 0,
        Lifetime::Declared(declared) => declared.checked_add(1)?,
        _ => return None,
    };
    if index < relations.tables.next_origin().index() {
        Some(OriginId::new(index))
    } else {
        None
    }
}

fn first_unmet(relations: &mut Relations, scope: &Scope<'_>) -> Result<(), Error>
    requires { Serves scope.now relations.old.tables }
{
    let all_unmet = unmet_bounds(relations, scope);
    relations.tables.fault()?;
    match all_unmet.first() {
        Some(unmet) => Err(Error::MustOutlive {
            longer: relations.subject(unmet.longer),
        }),
        None => Ok(()),
    }
}
