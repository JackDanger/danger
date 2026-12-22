// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function's generics, parameters and result, in that order.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use HasItem, HaveTheirTraits };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::collect::Declared;
use crate::error::Outcome;
use crate::headers::function::{
    assume_in_inputs, declaration, declare_generics, declare_parameters, parameters,
    returns_impl_trait, trait_behind,
};
use crate::headers::results::output_type;
use crate::headers::scope_in_owner;
use crate::scope::{Elision, Preset, Scope, own_count};
use crate::terms::Arguments;
use syntax::Function;
use types::proved::Inference;
use types::{Item, Receiver, Ty};

/// The parameters, the receiver and what a call gives.
pub(super) fn signature_parts<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Function<'a>,
    preset: Option<&Preset>,
    unwritten: &mut Vec<Item>,
) -> Outcome<(Arguments, Option<Receiver>, Ty)>
    requires ready { IsReady scope.old types.old }
    requires owner { IfSome entry.now.home.owner (HasItem (items_of scope.old)) }
    requires list { HaveTheirTraits (items_of scope.old) unwritten.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (λ it. HasAll types.new.table it.0.terms × Has types.new.table it.2) }
    ensures list { HaveTheirTraits (items_of scope.old) unwritten.new }
{
    if let Some(lifetimes) = preset {
        scope.preset_lifetimes(written.generics(), lifetimes);
    }
    declare_generics(scope, types, entry, written)?;
    take_bounds_of_trait(scope, types, entry, written, preset);

    scope.set_elision(Elision::Declare);
    let is_alone = stands_alone(scope, entry, written);
    scope.declare_values(is_alone);
    let (inputs, receiver, borrow) = parameters(scope, types, entry, written)?;
    let given = inputs.terms.as_slice();
    assume_in_inputs(scope, types, entry, written, given);

    let output = output_type(scope, types, entry, written, borrow, unwritten)?;
    Ok((inputs, receiver, output))
}

/// Whether no header depends on its signature, or fixes it.
fn stands_alone(scope: &Scope<'_>, entry: &Declared<'_>, written: Function<'_>) -> bool
    requires { IfSome entry.now.home.owner (HasItem (items_of scope.now)) }
{
    trait_behind(scope.items(), entry.home.owner).is_none()
        && written.body().is_some()
        && written.abi().is_none()
        && !(entry.item.is_async() || entry.item.is_asm() || returns_impl_trait(written))
}

/// An impl's method may leave out some of its trait's bounds, or write them in another order.
fn take_bounds_of_trait<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Function<'a>,
    preset: Option<&Preset>,
)
    requires ready { IsReady scope.old types.old }
    requires owner { IfSome entry.now.home.owner (HasItem (items_of scope.old)) }
    requires traits { HasTraits (items_of scope.old) }
    ensures { Declares scope.old scope.new types.old types.new }
{
    let Some(declared) = declaration(scope.items(), entry) else {
        return;
    };
    if own_count(declared) == 0 {
        return;
    }

    let mut other = scope_in_owner(scope.definitions(), types, entry);
    other.is_in_table = true;
    if let Some(lifetimes) = preset {
        other.preset_lifetimes(written.generics(), lifetimes);
    }
    if let Ok(bounds) = declare_parameters(&mut other, types, entry, written)
        && other.assume_from_trait(types, declared, &bounds).is_some()
        && !other.has_same_bounds(types, scope)
    {
        *scope = other;
    }
}
