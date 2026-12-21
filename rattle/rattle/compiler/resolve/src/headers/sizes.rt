// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's impls that are for, or dereference to, something with no size.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use IsBound };
ghost { from Rattle.types.specs.Ranges use Grows };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use super::families::check_plain_type;
use super::impls::associated::with_binding;
use crate::error::Outcome;
use crate::resolver::Shape;
use crate::scope::sizes::{first_child, named_sized};
use crate::scope::{Elision, Scope, access_of, is_self};
use crate::terms::{TraitBound, trait_of};
use crate::{Definitions, Error, Feature};
use base::{ItemId, Span};
use syntax::{GenericArgument, ItemKind as Written, Polarity, Predicate, Type};
use traits::may_match;
use types::proved::Inference;
use types::{Access, Head, Item, ItemKind, Items, LangItem, Owner, Parameter, Receiver, Ty};
use walk::Preorder;

/// Nothing holds such an impl's associated types. And it goes with its trait, so that every crate that
/// could call it has it.
pub(super) fn check_unsized_impl(
    definitions: &Definitions,
    written: syntax::Impl<'_>,
    trait_id: ItemId,
) -> Outcome<()> {
    if definitions.is_local(trait_id)
        && written.polarity() == Polarity::Positive
        && written.name().is_none()
        && !has_other_members(written)
    {
        Ok(())
    } else {
        Err((
            written.self_type().span(),
            Error::Unsupported(Feature::UnsizedImpl),
        ))
    }
}

fn has_other_members(written: syntax::Impl<'_>) -> bool {
    for index in 0..written.members().len() {
        if matches!(
            written.members().element(index).kind(),
            Written::TypeAlias { .. } | Written::Ghost { .. }
        ) {
            return true;
        }
    }
    false
}

/// Nothing else compares such an impl with its trait. A call checks its receiver against the trait's, and
/// takes all else from the impl. So the receiver has to be the same, and no bound may be left out.
pub(super) fn check_unsized_method(
    items: &Items,
    owner: ItemId,
    method: &Item,
    written: syntax::Function<'_>,
) -> Outcome<()> {
    let Some(trait_id) = unsized_trait(items, owner) else {
        return Ok(());
    };
    let span = written.name().span();
    let Some(declared) = items.find_child(trait_id, method.name()) else {
        return Err((span, Error::UnknownMember));
    };

    if let ItemKind::Function(signature) = declared.kind()
        && matches!(signature.owner(), Owner::Trait(..))
        && signature.receiver() == written_receiver(written)
        && own_bounds(items, declared) == own_bounds(items, method)
    {
        return Ok(());
    }
    Err((span, Error::UnlikeTraitMethod))
}

/// The trait that an impl is of, if it is for `str` or `[T]`.
pub(crate) fn unsized_trait(items: &Items, owner: ItemId) -> Option<ItemId> {
    let item = items.find(owner)?;
    match item.kind() {
        ItemKind::Impl(it) if !item.is_impl_for_dyn() => it.unsized_trait(),
        _ => None,
    }
}

/// `self` by value is refused earlier.
fn written_receiver(written: syntax::Function<'_>) -> Option<Receiver> {
    match written.parameters().get(0)? {
        syntax::Parameter::Receiver { access, .. } => Some(Receiver::Reference(access_of(access)?)),
        _ => None,
    }
}

/// The trait of each of a method's own bounds, and how many types that bound gives, sorted. Only the
/// impl's takes its function pointers to be `Unconditional`, so that is left out.
fn own_bounds(items: &Items, method: &Item) -> Vec<(u64, usize)> {
    let (table, mut inherited) = (method.own_table(), method.generics().inherited());
    let mut bounds = Vec::new();
    for parameter in method.generics().parameters() {
        if inherited > 0 {
            inherited -= 1;
        } else if let Parameter::Witness(bound) = parameter
            && let Some(trait_id) = trait_of(table.head_at(*bound))
            && items.lang(LangItem::Unconditional) != Some(trait_id)
        {
            bounds.push((trait_id.to_bits(), table.children_at(*bound).len()));
        }
    }
    bounds.sort();
    bounds
}

/// A `Sized` that could be false would decide where the impl applies, so it can't just be dropped.
pub(super) fn check_sized_clauses(written: syntax::Impl<'_>, has_maybe_sized: bool) -> Outcome<()> {
    for index in 0..written.predicates().len() {
        if let Predicate::Bounded {
            subject: GenericArgument::Type(subject),
            bounds,
            ..
        } = written.predicates().element(index)
            && has_sized(bounds)
            && (!is_name(subject) || (has_maybe_sized && is_self(subject)))
        {
            return Err((subject.span(), Error::SizeBound));
        }
    }
    Ok(())
}

fn has_sized<'s>(bounds: syntax::List<'s, syntax::Bound<'s>>) -> bool {
    for index in 0..bounds.len() {
        if named_sized(bounds.element(index)).is_some() {
            return true;
        }
    }
    false
}

fn is_name(written: Type<'_>) -> bool {
    matches!(written.kind(), syntax::TypeKind::Path(path) if path.as_ident().is_some())
}

/// What an impl of `Deref` or `DerefMut` implements instead, if its target is `str` or `[T]`.
pub(super) fn unsized_deref<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    written: syntax::Impl<'a>,
    bound: TraitBound,
) -> Outcome<Option<TraitBound>>
    requires ready { IsReady scope.old types.old }
    requires bound { IsBound (items_of scope.old) types.old.table bound }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (λ it. IfSome it (IsBound (items_of scope.old) types.new.table)) }
{
    let lang = scope.items().present(bound.trait_id).lang();
    let Some(self_ty) = first_child(types, bound.ty) else {
        return Ok(None);
    };
    let span = written.self_type().span();

    if lang == Some(LangItem::DerefMut) && scope.settings().unsized_syntax {
        if has_impl(scope.definitions(), types, LangItem::DerefSlice, self_ty) {
            return Ok(Some(lang_bound(scope, types, span, LangItem::DerefSliceMut, self_ty)?));
        }
        // Its `Deref` may be yet to come.
        if !scope.definitions().is_last_resort()
            && !has_impl(scope.definitions(), types, LangItem::Deref, self_ty)
        {
            return Err((span, Error::Unavailable));
        }
    }

    if lang == Some(LangItem::Deref)
        && let Some(target) = only_target(written)
        && scope.is_text_or_slice(target)
    {
        return Ok(Some(deref_to(scope, types, self_ty, target)?));
    }
    Ok(None)
}

fn deref_to<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    self_ty: Ty,
    target: Type<'a>,
) -> Outcome<TraitBound>
    requires ready { IsReady scope.old types.old }
    requires has { Has types.old.table self_ty }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (IsBound (items_of scope.old) types.new.table) }
{
    let span = target.span();
    let syntax::TypeKind::Slice(inner) = target.kind() else {
        return Ok(lang_bound(scope, types, span, LangItem::DerefStr, self_ty)?);
    };

    scope.set_elision(Elision::Forbidden);
    let element = scope.ty(types, inner)?;
    let bound = lang_bound(scope, types, span, LangItem::DerefSlice, self_ty)?;
    let Some(part) = scope.definitions().part_named(bound.trait_id, "Elem") else {
        return Err((span, Error::UnknownMember));
    };
    Ok(bound.like(with_binding(types, bound.ty, part, element)))
}

fn lang_bound(
    scope: &Scope<'_>,
    types: &mut Inference,
    span: Span,
    lang: LangItem,
    self_ty: Ty,
) -> Outcome<TraitBound>
    requires { Has types.old.table self_ty }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { IfOk result (IsBound (items_of scope.now) types.new.table) }
{
    match scope.lang_trait(lang) {
        Some(trait_id) => Ok(TraitBound::new(scope.items(), types, trait_id, &[self_ty])),
        None => Err((span, Error::MissingLangItem(lang))),
    }
}

/// The `T` of `type Target = T;`, if the impl has no other type.
fn only_target(written: syntax::Impl<'_>) -> Option<Type<'_>> {
    let mut found = None;
    for index in 0..written.members().len() {
        let member = written.members().element(index);
        if let Written::TypeAlias {
            name,
            generics,
            ty,
            ..
        } = member.kind()
        {
            if found.is_some()
                || name.as_str() != "Target"
                || !generics.is_empty()
                || check_plain_type(member).is_err()
            {
                return None;
            }
            found = Some(ty?);
        }
    }
    found
}

fn has_impl(definitions: &Definitions, types: &Inference, lang: LangItem, ty: Ty) -> bool
    requires { Has types.now.table ty }
{
    let Some(trait_id) = definitions.items().lang(lang) else {
        return false;
    };
    let (items, impls) = (
        definitions.items(),
        definitions.impls(Some(trait_id), types.head(ty)),
    );
    for &id in impls.as_slice() {
        if may_match(
            items.present(id).own_table(),
            items.present_impl(id).self_ty(),
            types,
            ty,
        ) {
            return true;
        }
    }
    false
}

/// What each pointer in a header would be, if the `?Sized` parameter behind it had no size.
pub(super) fn wide_heads(
    definitions: &Definitions,
    types: &Inference,
    header: Ty,
    maybe_sized: &[u32],
) -> Vec<ItemId>
    requires { Has types.now.table header }
{
    let mut heads = Vec::new();
    if maybe_sized.is_empty() {
        return heads;
    }

    let mut walk = Preorder::new(header);
    while let Some(part) = walk.next() {
        if has_argument_among(types, part, maybe_sized) {
            push_wide(definitions, types.head(part), &mut heads);
        }
        walk.enter(types.children(part));
    }
    heads
}

fn has_argument_among(types: &Inference, ty: Ty, parameters: &[u32]) -> bool
    requires { Has types.now.table ty }
{
    for &argument in types.children(ty) {
        if matches!(types.head(argument), Head::Parameter(index) if parameters.contains(&index)) {
            return true;
        }
    }
    false
}

fn push_wide(definitions: &Definitions, pointer: Head, heads: &mut Vec<ItemId>) {
    let items = definitions.items();
    if pointer == Head::Reference(Access::Shared) {
        heads.extend(items.lang(LangItem::RefDyn));
        heads.extend(items.lang(LangItem::RefSlice));
        heads.extend(items.lang(LangItem::RefStr));
    } else if pointer == Head::Reference(Access::Unique) {
        heads.extend(items.lang(LangItem::MutDyn));
        heads.extend(items.lang(LangItem::MutSlice));
    }

    for form in definitions.forms.all() {
        let thin = match form.shape {
            Shape::Reference => Head::Reference(Access::Shared),
            _ => Head::Named(form.origin),
        };
        if thin == pointer {
            heads.push(form.target);
        }
    }
}
