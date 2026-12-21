// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that a type names as its forms for a `dyn` or a tail.

ghost { from Rattle.resolve.specs.Scopes use Stays };

use crate::Error;
use crate::attributes::paths;
use crate::collect::Declared;
use crate::error::{Outcome, at};
use crate::names::Namespace;
use crate::scope::Scope;
use base::{ItemId, Span};
use types::{ItemKind, Parameter};

/// Gives the form for a `dyn`, if that borrows nothing.
pub(super) fn check_forms<'a>(
    scope: &mut Scope<'a>,
    entry: &Declared<'a>,
) -> Outcome<Option<ItemId>>
    ensures { Stays scope.old scope.new }
{
    let own = scope.lifetime_count();
    let dyn_form = form_with(scope, entry, "dyn_form", own, 1)?;
    form_with(scope, entry, "tail_form", own, 3)?;

    // A type either points to its `dyn` or ends in it.
    match (dyn_form, form_with(scope, entry, "tail_ref_form", 1, 1)?) {
        (Some(_), Some((_, span))) => Err((span, Error::MisplacedAttribute)),
        (_, Some((_, span))) if own > 0 => Err((span, Error::MisplacedAttribute)),
        (Some((id, _)), _) if own == 0 => Ok(Some(id)),
        _ => Ok(None),
    }
}

/// The type that an attribute names, which has to take this many lifetimes and types.
fn form_with<'a>(
    scope: &mut Scope<'a>,
    entry: &Declared<'a>,
    attribute: &str,
    lifetimes: usize,
    types: usize,
) -> Outcome<Option<(ItemId, Span)>>
    ensures { Stays scope.old scope.new }
{
    let written = paths(entry.item.attributes(), attribute)?;
    let Some(&path) = written.as_slice().first() else {
        return Ok(None);
    };
    let id = scope.whole_path(path, Namespace::Types)?.id();
    let form = at(path.span(), scope.item(id))?;
    let parameters = form.generics().parameters();
    if matches!(form.kind(), ItemKind::Type(_))
        && form.generics().lifetimes().len() == lifetimes
        && parameters.len() == types
        && are_types(parameters)
    {
        Ok(Some((id, path.span())))
    } else {
        Err((path.span(), Error::MalformedAttribute))
    }
}

fn are_types(parameters: &[Parameter]) -> bool {
    for parameter in parameters {
        if !matches!(parameter, Parameter::Type(_)) {
            return false;
        }
    }
    true
}
