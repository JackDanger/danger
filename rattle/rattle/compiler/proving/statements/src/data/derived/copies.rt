// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Elaboration drops a `Copy` tuple or array as a whole, so a derived drop's claims cite that impl too.

use super::{Wanted, fitting_impls};
use crate::scope::{Arguments, Form, Scope, Shape, Value, find_impl};
use crate::{Error, Feature};
use base::ItemId;
use types::{Access, Head, HeadRef, LangItem, ParameterRef, TraitRef};

/// What a derived method passes in place of this witness, which is for a part of `field`.
pub(super) fn dropping_copies<'a>(
    scope: &mut Scope<'a>,
    of: TraitRef<'a>,
    field: &Value<'a>,
    witness: Value<'a>,
) -> Result<Value<'a>, Error> {
    if of.item().lang() != Some(LangItem::Drop)
        || !matches!(witness.as_impl(), Some(it) if matches!(it.self_ty().head(), Head::Tuple | Head::Array))
    {
        return Ok(witness);
    }
    let (ty, copy) = (
        scope.part(&witness, 0)?,
        scope.lang_item(LangItem::Copy)?.id(),
    );
    if !is_copy(scope, copy, &ty)
        || is_copy(scope, copy, field)
        || holds_witness_by_parts(scope, of)
    {
        return Ok(witness);
    }

    let for_copy = scope.lang_item(LangItem::DropForCopy)?;
    let it = find_impl(scope.items(), for_copy.id()).ok_or(Error::Unsupported(
        Feature::DeriveOnField,
    ))?;
    let mut at = Arguments::none();
    at.values.push(ty.clone());
    at.values.push(ty);
    Ok(scope.witness_of(it, at))
}

fn is_copy<'a>(scope: &Scope<'a>, copy: ItemId, whole: &Value<'a>) -> bool {
    let mut pending = vec![whole.clone()];
    while let Some(ty) = pending.pop() {
        let Some(mut parts) = copied_parts(scope, copy, &ty) else {
            return false;
        };
        pending.append(&mut parts);
    }
    true
}

/// The type is `Copy` if all of these are.
fn copied_parts<'a>(scope: &Scope<'a>, copy: ItemId, ty: &Value<'a>) -> Option<Vec<Value<'a>>> {
    match ty.shape() {
        Shape::Built(
            Head::Scalar(_)
            | Head::Never
            | Head::Pointer { .. }
            | Head::Function { .. }
            | Head::Reference(Access::Shared),
        ) => return Some(Vec::new()),
        Shape::Built(Head::Tuple) => return Some(ty.arguments().values),
        Shape::Built(Head::Array) => return Some(vec![ty.arguments().values.first()?.clone()]),
        _ => {}
    }

    let wanted = Wanted::for_type(ty);
    for witness in &scope.assumed() {
        if matches!(witness.form(), Form::Assumed(of) if of.id() == copy)
            && wanted.is_each_of(witness.others())
        {
            return Some(Vec::new());
        }
    }

    let (open, mut parts) = (fitting_impls(scope, copy, &wanted).pop()?, Vec::new());
    for parameter in &open.it.implementation.item().parameters() {
        for (index, value) in &open.matched {
            if matches!(parameter, ParameterRef::Witness(bound)
                if bound.of.id() == copy && bound.subject.head() == Head::Parameter(*index))
            {
                parts.push(value.clone());
            }
        }
    }
    Some(parts)
}

/// Whether a field's type holds an aggregate's witness of this trait, `Drop` or `Clone`. Then the whole
/// method goes by parts.
pub(super) fn holds_witness_by_parts(scope: &Scope<'_>, of: TraitRef<'_>) -> bool {
    let mut pending = Vec::new();
    if let Some(own) = find_impl(scope.items(), scope.item().id())
        && let HeadRef::Named(ty) = own.bound.subject.head_ref()
    {
        for (_, fields) in &ty.variants_with_fields() {
            for (_, field) in fields {
                pending.push(*field);
            }
        }
    }

    while let Some(ty) = pending.pop() {
        if of.item().lang() == Some(LangItem::Clone)
            && matches!(ty.head_ref(), HeadRef::Impl(it) if it.item().lang() == Some(LangItem::CloneForArray))
        {
            return true;
        }
        for child in ty.children() {
            if ty.head() == Head::BuiltIn(of.id())
                && matches!(child.head(), Head::Tuple | Head::Array)
            {
                return true;
            }
            pending.push(child);
        }
    }
    false
}
