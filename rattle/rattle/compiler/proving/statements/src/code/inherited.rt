// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The associated types that a `dyn` fixes in a supertrait, like the `u8` of `DoubleEndedIterator<Item = u8>`.

use crate::scope::{Form, Scope, Value};
use crate::traits::object_traits::{Role, role_of};
use crate::{Error, Feature};
use base::checked;
use types::TraitRef;

/// Each comes after the index of its slot in the trait.
pub(super) fn inherited_types<'a>(
    of: TraitRef<'a>,
    bound: &Value<'a>,
) -> Result<Vec<(u32, Value<'a>)>, Error> {
    let (scope, mut all) = (Scope::new(of.item())?, Vec::new());
    for slot in scope.slots() {
        if matches!(role_of(of, slot), Some(Role::Inherited))
            && let [_, route @ ..] = slot.path.as_slice()
        {
            all.push((checked::to_u32(slot.index), fixed_at(bound, route)?));
        }
    }
    Ok(all)
}

fn fixed_at<'a>(bound: &Value<'a>, route: &[u32]) -> Result<Value<'a>, Error> {
    for binding in bound.others() {
        if let Some(ty) = follow(binding, route) {
            return Ok(ty);
        }
    }
    Err(Error::Unsupported(Feature::Dyn))
}

fn follow<'a>(mut value: &Value<'a>, route: &[u32]) -> Option<Value<'a>> {
    for &wanted in route {
        match value.form() {
            Form::Binding(index, inner) if *index == wanted => value = inner,
            _ => return None,
        }
    }
    Some(value.clone())
}
