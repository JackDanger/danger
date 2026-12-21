// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The values that an impl gives its trait's associated types.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use HasTrait, IsBound };
ghost { from Rattle.types.specs.Ranges use Grows, HasBoth };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Results use IfOk };

use crate::Error;
use crate::collect::Declared;
use crate::error::{Outcome, at};
use crate::headers::families::check_plain_type;
use crate::scope::{Fact, Scope, with_bindings_sorted};
use crate::terms::{Arguments, TraitBound, under_binder};
use base::{ItemId, SmallVec, Span};
use syntax::ItemKind as Written;
use types::proved::Inference;
use types::{Head, Ty};

/// `type Name = value;`
#[derive(Clone, Copy)]
struct Given<'a> {
    name: Span,
    part: u32,
    value: syntax::Type<'a>,
}

/// Binds each plain associated type in the impl's bound. One may name a later one, so this goes round
/// until none is left.
pub(super) fn with_associated_types<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: syntax::Impl<'a>,
    plain: TraitBound,
) -> Outcome<Ty>
    requires ready { IsReady scope.old types.old }
    requires plain { IsBound (items_of scope.old) types.old.table plain }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (Has types.new.table) }
{
    let own = Head::Impl(entry.path.id());
    let witness = scope.own_arguments(types).make(types, own);

    let (mut bound, mut pending) = (plain.ty, given_types(scope, written, plain.trait_id)?);
    scope.add_fact(types, Fact::new(plain, witness));
    while !pending.is_empty() {
        let (mut failed, mut outcome) = (SmallVec::new(), Ok(()));
        for &given in pending.as_slice() {
            match scope.ty_without(types, given.name, given.value, own) {
                Ok(value) => {
                    bound = with_binding(types, bound, given.part, value);
                    scope.add_fact(types, Fact::new(plain.like(bound), witness));
                }
                Err(error) if may_need_another(error.1) => {
                    failed.push(given);
                    outcome = likelier_cause(outcome, error);
                }
                Err(error) => return Err(error),
            }
        }

        if failed.len() == pending.len() {
            outcome?;
        }
        pending = failed;
    }
    Ok(bound)
}

fn may_need_another(error: Error) -> bool {
    matches!(error, Error::Unavailable | Error::UnmetBound)
}

/// The earlier error, unless that only says that its type waits for something else.
fn likelier_cause(earlier: Outcome<()>, later: (Span, Error)) -> Outcome<()> {
    match earlier {
        Err(error) if error.1 != Error::Unavailable || later.1 == Error::Unavailable => Err(error),
        _ => Err(later),
    }
}

/// Checks that the impl has each of the trait's types once, and gives those with no parameters.
fn given_types<'a>(
    scope: &Scope<'a>,
    written: syntax::Impl<'a>,
    trait_id: ItemId,
) -> Outcome<SmallVec<Given<'a>>>
    requires { HasTrait (items_of scope.now) trait_id }
{
    let (mut given, mut parts) = (SmallVec::new(), SmallVec::new());
    for index in 0..written.members().len() {
        let member = written.members().element(index);
        let Written::TypeAlias {
            name,
            generics,
            bounds,
            ty,
            ..
        } = member.kind()
        else {
            continue;
        };
        check_plain_type(member)?;
        if !bounds.is_empty() {
            return Err((name.span(), Error::MisplacedBound));
        }

        let part = scope
            .definitions()
            .part_named(trait_id, name.as_str())
            .ok_or((name.span(), Error::UnknownMember))?;
        if parts.as_slice().contains(&part) {
            return Err((name.span(), Error::DuplicateName));
        } else if generics.is_empty() != scope.is_type_part(trait_id, part) {
            return Err((name.span(), Error::WrongParameters));
        }

        parts.push(part);
        if generics.is_empty() {
            let value = ty.ok_or((name.span(), Error::MissingType))?;
            given.push(Given {
                name: name.span(),
                part,
                value,
            });
        } else {
            // A generic one is given by two hidden impls.
            parts.push(part.saturating_add(1));
        }
    }

    at(
        written.self_type().span(),
        scope.check_all_given(trait_id, parts.len()),
    )?;
    Ok(given)
}

pub(crate) fn with_binding(types: &mut Inference, bound: Ty, part: u32, value: Ty) -> Ty
    requires { HasBoth types.old.table bound value }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    let inside = under_binder(types, value);
    let mut parts = Arguments::of(types, bound);
    parts.push(types.make(Head::Binding(part), &[], &[inside]));
    parts.terms = with_bindings_sorted(types, parts.terms.as_slice());
    parts.make(types, types.head(bound))
}
