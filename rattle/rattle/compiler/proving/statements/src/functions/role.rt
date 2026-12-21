// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a function's clauses are its own or its trait's.

use crate::clauses::plain_clauses;
use crate::functions::summarizing::has_starred_clause;
use crate::scope::Value;
use crate::stating::Written;
use crate::terms::Terms;
use crate::traits::generic_methods::inherited_arguments;
use crate::{Error, Flaw, Summary};
use base::ItemId;
use types::{FunctionRef, OwnerRef};

/// Where a function's `requires` and `ensures` come from.
#[derive(Clone, Drop)]
pub(super) enum Role<'a> {
    Function,
    /// With the witness that `Self` has the trait.
    TraitMethod(ItemId, Value<'a>),
    /// With its trait's method, and the impl as a witness.
    ImplMethod(FunctionRef<'a>, Value<'a>),
}

pub(super) fn role_of<'a>(
    written: &Written<'a>,
    function: FunctionRef<'a>,
    summary: &Summary,
    terms: &mut Terms<'a>,
) -> Result<Role<'a>, Error> {
    let at = terms.scope.own();
    match &function.owner() {
        OwnerRef::Trait(owner, _) => Ok(Role::TraitMethod(
            owner.id(),
            inherited_arguments(owner.item(), &at)
                .values
                .last()
                .cloned()
                .ok_or(Error::IllFormed(Flaw::MissingArgument))?,
        )),
        OwnerRef::Impl(owner) if let Some(it) = owner.with_trait() => {
            // Every `async fn` ensures what its future does.
            let has_ensures = if function.get().is_async() {
                !plain_clauses(written.syntax, "ensures").is_empty()
                    || !plain_clauses(written.syntax, "canceled").is_empty()
            } else {
                summary.has_ensures
            };
            if summary.has_requires && written.closure.is_none()
                || has_ensures
                || has_starred_clause(written.syntax)
                || !summary.ghosts.is_empty()
            {
                return Err(Error::ClauseOnImplMethod);
            }

            let (method, witness) = terms.implemented(it, function, &at)?;
            Ok(Role::ImplMethod(method, witness))
        }
        _ => Ok(Role::Function),
    }
}
