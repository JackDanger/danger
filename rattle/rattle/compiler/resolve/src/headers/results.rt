// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's method that returns `impl Trait` or is `async`.
//!
//! With a body it is `final`, so its result is one type, as a function's is. Without one, its result
//! is a generic associated type that takes all of the method's arguments.

ghost { from Rattle.resolve.specs.Presence use CanJoin };
ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use AreBounds, HasItem, HaveTheirTraits };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::collect::{Declared, Kind};
use crate::error::{Outcome, at};
use crate::headers::families::{applied_type, bounds_item, hidden_impl, hidden_trait, push_plain};
use crate::headers::function::{
    called_type, declaration, declare_generics, elide_result, owner_of, parameters, result_type,
    returns_impl_trait,
};
use crate::headers::scope_in_owner;
use crate::scope::{Elision, Generic, Scope, Subject, identity, impl_types_in};
use crate::terms::{Arguments, TraitBound, add_item, add_items, under_binder};
use crate::{Definitions, Error, Feature};
use base::{ItemId, Name, Span, checked};
use syntax::{Bound, Function, ItemKind as Written, List};
use types::proved::Inference;
use types::{
    FAMILY_TYPE, Family, Head, Item, ItemKind, Items, LangItem, Lifetime, Owner, Part, Table, Ty,
};
use walk::Preorder;

/// It ends the name of the first family. Source can't spell it.
pub(crate) const RESULT: &str = "-result";

pub(super) fn hides_result(member: syntax::Item<'_>) -> bool {
    matches!(member.kind(), Written::Function(it) if member.is_async() || returns_impl_trait(it))
}

/// Such a method is resolved with the free functions, since its result copies a trait's methods.
pub(crate) fn is_late(owner: &Declared<'_>, member: syntax::Item<'_>) -> bool {
    owner.kind == Kind::Trait
        && matches!(member.kind(), Written::Function(it) if it.body().is_some())
        && hides_result(member)
}

/// That of the first family, if a trait's member has one.
pub(super) fn result_name(member: syntax::Item<'_>) -> Option<String> {
    match member.kind() {
        Written::Function(it) if it.body().is_none() && hides_result(member) => Some(name_for(
            it.name().as_str(),
        )),
        _ => None,
    }
}

fn name_for(method: &str) -> String {
    format!("{method}{}", RESULT)
}

fn family_named<'a>(items: &'a Items, trait_id: ItemId, name: &str) -> Option<Family<'a>> {
    items.as_family(items.find_child(trait_id, name)?.id())
}

pub(super) fn has_hidden_result(items: &Items, trait_id: ItemId, method: &str) -> bool {
    family_named(items, trait_id, &name_for(method)).is_some()
}

/// One of the two hidden traits. The second waits for the first.
pub(super) fn result_family<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    entry: &Declared<'a>,
    owner: ItemId,
    written: Function<'a>,
) -> Outcome<Item>
    requires { HasTraits definitions.now.items }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (CanJoin definitions.now.items) }
{
    let (span, name) = (written.name().span(), name_for(written.name().as_str()));
    if !definitions.has_owner(&entry.home) {
        return Err((span, Error::Unavailable));
    }
    at(span, definitions.check_finished(owner))?;

    let mut scope = scope_in_owner(definitions, types, entry);
    declare_inputs(&mut scope, types, entry, written)?;
    if scope.has_own_bound_on_inherited(types) || has_const_parameter(written) {
        return Err((span, Error::Unsupported(Feature::RequiredResult)));
    }
    if entry.path.id() == owner.child(&name) {
        return type_family(&mut scope, types, entry, written);
    }

    let first = family_named(definitions.items(), owner, &name).ok_or((span, Error::Unavailable))?;
    let subject = own_result(&scope, types, first);
    let bounds = own_bounds(&mut scope, types, entry, written, subject)?;
    bounds_item(&scope, types, entry, &bounds)
}

/// For a hidden trait that has a method's parameters. It assumes what the method's borrows imply.
fn declare_inputs<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Function<'a>,
) -> Outcome<()>
    requires ready { IsReady scope.old types.old }
    requires owner { IfSome entry.now.home.owner (HasItem (items_of scope.old)) }
    ensures { Declares scope.old scope.new types.old types.new }
{
    scope.is_in_table = true;
    declare_generics(scope, types, entry, written)?;
    scope.set_elision(Elision::Declare);
    let (inputs, _, borrow) = parameters(scope, types, entry, written)?;
    scope.assume_borrows(types, inputs.terms.as_slice());
    elide_result(scope, borrow);
    Ok(())
}

fn has_const_parameter(written: Function<'_>) -> bool {
    for index in 0..written.generics().len() {
        if let syntax::GenericKind::Const { .. } = written.generics().element(index).kind() {
            return true;
        }
    }
    false
}

fn type_family<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Function<'a>,
) -> Outcome<Item>
    requires { IsReady scope.old types.old }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (CanJoin (items_of scope.old)) }
{
    let own = scope.add_parameter(types, Generic::OwnWitness);
    let subject = types.make(Head::Part(FAMILY_TYPE), &[], &[own]);
    if !entry.item.is_async() {
        assume_written(scope, types, subject, only_impl_type(written)?.1, false)?;
    }

    let (table, generics) = scope.export(types);
    let mut parts = vec![Part::Type(Name::new("Self"))];
    push_plain(Part::Type(Name::new(entry.path.last())), &mut parts);
    hidden_trait(scope.items(), entry, table, generics, parts)
}

/// Like any trait, the second family takes two turns, and has no bounds after the first.
fn own_bounds<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Function<'a>,
    subject: Ty,
) -> Outcome<Vec<TraitBound>>
    requires ready { IsReady scope.old types.old }
    requires has { Has types.old.table subject }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (λ it. AreBounds (items_of scope.old) types.new.table it) }
{
    let id = entry.path.id();
    scope.add_parameter(types, Generic::OwnWitness);
    if !scope.definitions().has_own_trait(id) {
        return Ok(Vec::new());
    }

    scope.open_trait(types, id);
    assume_promised(scope, types, entry.item.is_async(), written, subject)?;
    if scope.implicit_drop().is_some() {
        scope.assume_drop(types, subject);
    }
    scope.assume_clone(types, subject);
    let span = written.name().span();
    at(span, scope.assume_open_drops(types, subject))?;
    Ok(scope.close_trait())
}

fn assume_promised<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    is_async: bool,
    written: Function<'a>,
    subject: Ty,
) -> Outcome<()>
    requires ready { IsReady scope.old types.old }
    requires has { Has types.old.table subject }
    ensures { Declares scope.old scope.new types.old types.new }
{
    if !is_async {
        return assume_written(scope, types, subject, only_impl_type(written)?.1, true);
    }
    let output = match written.result() {
        Some(ty) if returns_impl_trait(written) => {
            return Err((ty.span(), Error::Unsupported(Feature::ReturnedImplTrait)));
        }
        Some(ty) => scope.ty(types, ty)?,
        None => types.leaf(Head::Scalar(types::Scalar::Unit)),
    };
    at(
        written.name().span(),
        assume_future(scope, types, subject, output),
    )
}

fn assume_future(
    scope: &mut Scope<'_>,
    types: &mut Inference,
    subject: Ty,
    output: Ty,
) -> Result<(), Error>
    requires ready { IsReady scope.old types.old }
    requires has { Has types.old.table subject × Has types.old.table output }
    ensures { Declares scope.old scope.new types.old types.new }
{
    let trait_id = scope
        .lang_trait(LangItem::Future)
        .ok_or(Error::MissingLangItem(LangItem::Future))?;
    let parts = [subject, scope.fix(types, trait_id, "Output", output)?];
    let bound = TraitBound::new(scope.items(), types, trait_id, &parts);
    scope.assume(types, bound);
    Ok(())
}

/// Either the traits or the lifetimes.
fn assume_written<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    subject: Ty,
    bounds: List<'a, Bound<'a>>,
    wants_traits: bool,
) -> Outcome<()>
    requires ready { IsReady scope.old types.old }
    requires has { Has types.old.table subject }
    ensures { Declares scope.old scope.new types.old types.new }
{
    for index in 0..bounds.len() {
        if matches!(bounds.element(index), Bound::Trait { .. }) == wants_traits {
            scope.assume_bound(types, Subject::Known(subject), bounds.element(index))?;
        }
    }
    Ok(())
}

fn only_impl_type<'s>(written: Function<'s>) -> Outcome<(Span, List<'s, Bound<'s>>)> {
    let result = written
        .result()
        .ok_or((written.name().span(), Error::MissingType))?;
    let mut found = impl_types_in(result);
    let nested = (
        result.span(),
        Error::Unsupported(Feature::SeveralRequiredImpls),
    );
    if found.len() > 1 {
        return Err(nested);
    }
    found.pop().ok_or(nested)
}

/// The family's type, at the method's own parameters.
fn own_result(scope: &Scope<'_>, types: &mut Inference, family: Family<'_>) -> Ty
    requires { IsReady scope.now types.old }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    let outer = family.outer().generics();
    let inherited = identity(types, outer.lifetimes().len(), 0, outer.parameters().len());
    applied_type(scope, types, &inherited, family.index())
}

/// What a call gives.
pub(super) fn output_type<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Function<'a>,
    borrow: Option<Lifetime>,
    unwritten: &mut Vec<Item>,
) -> Outcome<Ty>
    requires ready { IsReady scope.old types.old }
    requires owner { IfSome entry.now.home.owner (HasItem (items_of scope.old)) }
    requires list { HaveTheirTraits (items_of scope.old) unwritten.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (Has types.new.table) }
    ensures list { HaveTheirTraits (items_of scope.old) unwritten.new }
{
    elide_result(scope, borrow);
    if let Owner::Trait(trait_id, _) = owner_of(scope.items(), entry)
        && hides_result(entry.item)
    {
        return required_result(scope, types, trait_id, written);
    }

    let result = result_type(scope, types, entry, written, unwritten)?;
    let output = called_type(scope, types, entry, written, result, unwritten)?;
    if let Some(declared) = declaration(scope.items(), entry)
        && let Some(impls) = result_impls(scope, types, entry, declared, output)
    {
        add_items(unwritten, impls);
    }
    Ok(output)
}

/// What a call of the trait's method gives.
fn required_result<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    trait_id: ItemId,
    written: Function<'a>,
) -> Outcome<Ty>
    requires { IsReady scope.old types.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (Has types.new.table) }
{
    let family = family_named(scope.items(), trait_id, &name_for(written.name().as_str())).ok_or((
        written.name().span(),
        Error::Unavailable,
    ))?;
    let ty = own_result(scope, types, family);
    match written.result() {
        Some(result) if returns_impl_trait(written) => {
            scope.add_returned(types, only_impl_type(written)?.0, ty);
            scope.ty(types, result)
        }
        _ => Ok(ty),
    }
}

/// The hidden impls by which an impl's method gives its result. If it doesn't fit its `declared`
/// signature there are none, and checking the impl reports that.
fn result_impls(
    scope: &Scope<'_>,
    types: &mut Inference,
    entry: &Declared<'_>,
    declared: &Item,
    output: Ty,
) -> Option<Vec<Item>>
    requires ready { IsReady scope.now types.old }
    requires has { Has types.old.table output }
    ensures keeps { Grows types.old.table types.new.table }
    ensures names { IfSome result (λ it. HaveTheirTraits (items_of scope.now) it) }
{
    let ItemKind::Function(signature) = declared.kind() else {
        return None;
    };
    let name = name_for(declared.name());
    let family = family_named(scope.items(), signature.owner().enclosing_trait()?, &name)?;
    let pattern = *declared.own_table().children_at(signature.ty()).first()?;
    let value = value_at(declared.own_table(), pattern, family, types, output)?;

    let arguments = scope.arguments_for_trait(types)?;
    if arguments.lifetimes.len() != declared.generics().lifetimes().len()
        || arguments.terms.len() != declared.generics().parameters().len()
    {
        return None;
    }
    both_impls(scope, types, entry, family, arguments, value)
}

fn both_impls(
    scope: &Scope<'_>,
    types: &mut Inference,
    method: &Declared<'_>,
    family: Family<'_>,
    mut arguments: Arguments,
    value: Ty,
) -> Option<Vec<Item>>
    requires ready { IsReady scope.now types.old }
    requires arguments { HasAll types.old.table arguments.terms }
    requires has { Has types.old.table value }
    ensures keeps { Grows types.old.table types.new.table }
    ensures names { IfSome result (λ it. HaveTheirTraits (items_of scope.now) it) }
{
    let second = scope.items().bounds_family(family.id())?;
    let of_bounds = impl_of(scope, types, method, second, &arguments)?;

    let inside = under_binder(types, value);
    arguments.push(types.make(Head::Binding(FAMILY_TYPE), &[], &[inside]));
    let mut both = Vec::new();
    add_item(
        &mut both,
        impl_of(scope, types, method, family, &arguments)?,
    );
    add_item(&mut both, of_bounds);
    Some(both)
}

fn impl_of(
    scope: &Scope<'_>,
    types: &mut Inference,
    method: &Declared<'_>,
    family: Family<'_>,
    arguments: &Arguments,
) -> Option<Item>
    requires ready { IsReady scope.now types.old }
    requires arguments { HasAll types.old.table arguments.now.terms }
    ensures keeps { Grows types.old.table types.new.table }
    ensures names { IfSome result (HasItsTraits (items_of scope.now)) }
{
    let outer = scope.items().find(method.home.owner?)?;
    let id = family.id();
    if !scope.items().has(id, types::Sort::Trait) {
        return None;
    }

    let entry = Declared {
        item: method.item,
        origin: method.origin,
        kind: method.kind,
        path: outer.path().child(family.item().name()),
        visibility: method.visibility,
        home: method.home,
        file: method.file,
        foreign: None,
    };
    hidden_impl(scope, types, &entry, id, arguments).ok()
}

/// The part of `ty` where `pattern` has the family's type.
fn value_at(table: &Table, pattern: Ty, family: Family<'_>, types: &Inference, ty: Ty) -> Option<Ty>
    requires own { Has table.now pattern }
    requires has { Has types.now.table ty }
    ensures { HasAny types.now.table result }
{
    let mut walk = Preorder::new((pattern, ty));
    while let Some((expected, part)) = walk.next() {
        if !matches!(table.head_at(expected), Head::Part(_)) {
            walk.enter_pairs(table.children_at(expected), types.children(part));
        } else if has_own_result(table, expected, family) {
            return Some(part);
        }
    }
    None
}

/// Whether a type holds the one that `own_result` makes. Another trait's family may have the same index.
fn has_own_result(table: &Table, ty: Ty, family: Family<'_>) -> bool
    requires { Has table.now ty }
{
    let own = Head::Parameter(checked::to_u32(family.outer().generics().written_count()));
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        let children = table.children_at(part);
        if table.head_at(part) == Head::Apply(family.index())
            && let Some(&witness) = children.first()
            && table.head_at(witness) == own
        {
            return true;
        }
        walk.enter(children);
    }
    false
}
