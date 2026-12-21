// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derived impl's members cite those of its fields' impls, so they can say nothing of a field that would lead back.

use super::find_impl;
use crate::data::{types_held, types_in_fields};
use crate::scope::{Form, Scope, Shape, Value};
use crate::{Error, if_stated};
use std::collections::BTreeSet;
use types::{DataRef, Head, HeadRef, Origin, TraitImplRef, TraitRef};
use walk::Preorder;

/// Whether a type's fields mention another, at any depth.
pub(crate) fn leads_to(from: DataRef<'_>, to: DataRef<'_>) -> bool {
    reaches(from, to, true)
}

/// The same, but not through a phantom argument.
pub(crate) fn holds(from: DataRef<'_>, to: DataRef<'_>) -> bool {
    reaches(from, to, false)
}

fn reaches(from: DataRef<'_>, to: DataRef<'_>, counts_phantoms: bool) -> bool {
    let (mut pending, mut seen) = (vec![from], BTreeSet::new());
    while let Some(next) = pending.pop() {
        let inner = if counts_phantoms {
            types_in_fields(next)
        } else {
            types_held(next)
        };
        for other in inner {
            if other.id() == to.id() {
                return true;
            }
            if other.item().krate() == to.item().krate() && seen.insert(other.id()) {
                pending.push(other);
            }
        }
    }
    false
}

/// Whether a witness has a derived impl of this trait whose members may cite `ty`'s.
pub(crate) fn recurs<'a>(
    scope: &mut Scope<'a>,
    witness: &Value<'a>,
    of: TraitRef<'a>,
    ty: DataRef<'a>,
) -> Result<bool, Error> {
    for (part, it, _) in &impls_within(witness) {
        if it.bound.of.id() == of.id()
            && it.implementation.get().origin() == Origin::Derived
            && may_cite(scope, part, ty)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether a witness's members may cite those of any impl for `ty`.
pub(crate) fn may_cite<'a>(
    scope: &mut Scope<'a>,
    witness: &Value<'a>,
    ty: DataRef<'a>,
) -> Result<bool, Error> {
    let (mut pending, mut seen) = (impls_within(witness), BTreeSet::new());
    while let Some((part, it, subject)) = pending.pop() {
        if subject.id() == ty.id() || holds(subject, ty) {
            return Ok(true);
        }
        if !leads_to(subject, ty) || !seen.insert(it.implementation.id()) {
            continue;
        }

        // It has a field like `Id<Node>`, whose impl takes `Node`'s only if it has such a bound.
        let at = scope.part(&part, 0)?.arguments();
        for (_, fields) in &subject.variants() {
            for declared in fields {
                let Some(field) = if_stated(scope.evaluate(*declared, &at))? else {
                    return Ok(true);
                };
                if mentions(&field, ty) {
                    let Some(found) = if_stated(find_impl(scope, it.bound.of, &field))? else {
                        return Ok(true);
                    };
                    pending.append(&mut impls_within(&found));
                }
            }
        }
    }
    Ok(false)
}

/// Whether a type has `ty` in it, or one that leads to `ty`.
fn mentions<'a>(whole: &Value<'a>, ty: DataRef<'a>) -> bool {
    let mut walk = whole.within();
    while let Some(part) = walk.next() {
        if matches!(part.as_data(), Some(it) if it.id() == ty.id() || leads_to(it, ty)) {
            return true;
        }
    }
    false
}

/// Each part of a witness that is an impl for a struct or an enum, with that impl and that type.
fn impls_within<'a>(witness: &Value<'a>) -> Vec<(Value<'a>, TraitImplRef<'a>, DataRef<'a>)> {
    let (mut found, mut walk) = (Vec::new(), Preorder::new(witness));
    while let Some(part) = walk.next() {
        // These have the same values whatever they mention.
        if !matches!(part.shape(), Shape::Built(Head::Pointer { .. } | Head::Function { .. } | Head::Dyn))
        {
            walk.enter(part.children().as_slice());
        }
        if let Form::Impl(it) = part.form()
            && let HeadRef::Named(subject) = it.bound.subject.head_ref()
        {
            found.push((part.clone(), *it, subject));
        }
    }
    found
}
