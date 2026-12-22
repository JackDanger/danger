// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that a function's result hides: one for each `impl Trait`, and one for each associated type
//! that those leave open.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Terms use AreBounds, ArePromises, HaveTheirTraits };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Results use IfOk };

use crate::collect::Declared;
use crate::error::{Outcome, at};
use crate::headers::function::opaque_type;
use crate::scope::{Promise, Scope, impl_types_in, is_outermost, record_promised};
use crate::terms::{Arguments, TraitBound, add_item, add_items};
use crate::{Error, Feature};
use base::{ItemId, Span};
use syntax::{Bound, List, Type};
use types::proved::Inference;
use types::{Head, Item, Lifetime, Origin, Ty, returned_type_name};

#[derive(Drop)]
struct Hidden {
    /// In the order of their numbers.
    heads: Vec<Head>,
    /// Those whose outermost `impl Trait` is still to come.
    inner: Vec<Inner>,
}

#[derive(Drop)]
struct Inner {
    span: Span,
    /// The lifetimes that its own bounds let it capture.
    captured: Vec<Lifetime>,
}

/// One `impl Trait`.
#[derive(Clone, Copy)]
struct Written<'a> {
    number: usize,
    span: Span,
    bounds: List<'a, Bound<'a>>,
    is_outermost: bool,
}

/// Resolves such a result. `items` gains each outermost type and its impls, and after each the types
/// inside it and theirs.
pub(super) fn opaque_result<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    output: Type<'a>,
    items: &mut Vec<Item>,
) -> Outcome<Ty>
    requires ready { IsReady scope.old types.old }
    requires list { HaveTheirTraits (items_of scope.old) items.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (Has types.new.table) }
    ensures list { HaveTheirTraits (items_of scope.old) items.new }
{
    let mut hidden = Hidden {
        heads: number_written(scope, types, entry, output)?,
        inner: Vec::new(),
    };

    // A bound may need the impls of a type inside it, so the last comes first.
    let (found, mut later) = (impl_types_in(output), Vec::new());
    for number in (0..found.len()).rev() {
        let (span, bounds) = found[number];
        let written = Written {
            number,
            span,
            bounds,
            is_outermost: is_outermost(output, span),
        };
        let mut own = written_items(scope, types, entry, written, &mut hidden)?;
        add_items(&mut own, later);
        later = own;
    }
    add_items(items, later);

    let whole = scope.ty(types, output)?;
    if scope.projects_returned(types, whole) {
        return Err((
            output.span(),
            Error::Unsupported(Feature::NestedReturnedImpl),
        ));
    }
    Ok(whole)
}

fn number_written<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    output: Type<'a>,
) -> Outcome<Vec<Head>>
    requires ready { IsReady scope.old types.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
{
    let mut heads = Vec::new();
    for (span, _) in impl_types_in(output) {
        at(span, scope.hide_another(types, entry.path.id(), &mut heads))?;
    }
    Ok(heads)
}

fn written_items<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Written<'a>,
    hidden: &mut Hidden,
) -> Outcome<Vec<Item>>
    requires ready { IsReady scope.old types.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures list { IfOk result (λ it. HaveTheirTraits (items_of scope.old) it) }
{
    let (head, mut own) = (head_at(entry, written.number), scope.own_arguments(types));
    let ty = own.make(types, head);
    let bounds = scope.trait_bounds(types, ty, written.bounds)?;
    let promises = at(written.span, scope.promises(types, ty, &bounds))?;
    let mut items = at(
        written.span,
        with_open_types(
            scope,
            types,
            entry,
            written.number,
            &promises,
            &mut hidden.heads,
        ),
    )?;

    let promised = scope.promised_lifetime(written.bounds, &promises)?;
    leave_out_uncaptured(scope, types, written, &promises, hidden, &mut own)?;

    let seen = own.make(types, head);
    scope.add_returned(types, written.span, seen);
    scope.assume_impls(types, &items, &own);
    record_promised(&mut items, promised, own.lifetimes.as_slice());
    Ok(items)
}

/// `own` changes only for an outermost type.
fn leave_out_uncaptured<'a>(
    scope: &mut Scope<'a>,
    types: &Inference,
    written: Written<'a>,
    promises: &[Promise],
    hidden: &mut Hidden,
    own: &mut Arguments,
) -> Outcome<()>
    requires ready { IsReady scope.old types.now }
    requires promises { ArePromises (items_of scope.old) types.now.table promises.now }
    requires own { HasAll types.now.table own.old.terms }
    ensures keeps { Stays scope.old scope.new }
    ensures own { HasAll types.now.table own.new.terms }
{
    if written.is_outermost {
        scope.keep_captured(types, written.bounds, promises, &hidden.heads, own)?;
        let inner = std::mem::replace(&mut hidden.inner, Vec::new());
        return check_inner_captures(&inner, own.lifetimes.as_slice());
    }

    let mut alone = own.after(0, 0);
    scope.keep_captured(types, written.bounds, promises, &hidden.heads, &mut alone)?;
    hidden.inner.push(Inner {
        span: written.span,
        captured: alone.lifetimes.as_slice().to_vec(),
    });
    Ok(())
}

/// An inner type has the arguments of the outermost, so its `use<..>` can leave out no more.
fn check_inner_captures(inner: &[Inner], captured: &[Lifetime]) -> Outcome<()> {
    for it in inner {
        for lifetime in captured {
            if *lifetime != Lifetime::Static && !it.captured.contains(lifetime) {
                return Err((it.span, Error::Unsupported(Feature::InnerCaptures)));
            }
        }
    }
    Ok(())
}

/// A type's items, and then those of each associated type that it leaves open, or that those do.
fn with_open_types(
    scope: &Scope<'_>,
    types: &mut Inference,
    entry: &Declared<'_>,
    number: usize,
    promises: &[Promise],
    heads: &mut Vec<Head>,
) -> Result<Vec<Item>, Error>
    requires ready { IsReady scope.now types.old }
    requires promises { ArePromises (items_of scope.now) types.old.table promises.now }
    ensures keeps { Grows types.old.table types.new.table }
    ensures list { IfOk result (λ it. HaveTheirTraits (items_of scope.now) it) }
{
    let (mut on_parts, mut next) = (Vec::new(), heads.len());
    let mut items = type_items(scope, types, entry, number, promises, heads, &mut on_parts)?;
    while next < heads.len() {
        let ty = scope.own_arguments(types).make(types, heads[next]);
        let declared = scope.promises(types, ty, &on_parts)?;
        add_items(
            &mut items,
            type_items(scope, types, entry, next, &declared, heads, &mut on_parts)?,
        );
        next += 1;
    }
    Ok(items)
}

/// A type and its impls. The types that it leaves open join `heads`, and their bounds join `on_parts`.
fn type_items(
    scope: &Scope<'_>,
    types: &mut Inference,
    entry: &Declared<'_>,
    number: usize,
    promises: &[Promise],
    heads: &mut Vec<Head>,
    on_parts: &mut Vec<TraitBound>,
) -> Result<Vec<Item>, Error>
    requires ready { IsReady scope.now types.old }
    requires promises { ArePromises (items_of scope.now) types.old.table promises.now }
    requires bounds { AreBounds (items_of scope.now) types.old.table on_parts.old }
    ensures keeps { Grows types.old.table types.new.table }
    ensures bounds { AreBounds (items_of scope.now) types.new.table on_parts.new }
    ensures list { IfOk result (λ it. HaveTheirTraits (items_of scope.now) it) }
{
    let (function, count) = (entry.path.id(), heads.len());
    let mut closed = scope.close_all(types, function, promises, heads)?;
    if heads.len() > count {
        scope.add_bounds_on_parts(types, &closed, on_parts)?;
    }

    let (name, origin) = (returned_type_name(number), Origin::Opaque(function));
    let (path, mut items) = (entry.path.child(&name), Vec::new());
    add_item(&mut items, opaque_type(scope, types, entry, &name, origin));
    scope.keep_all(types, &path, origin, &mut closed, &mut items)?;
    Ok(items)
}

fn head_at(entry: &Declared<'_>, number: usize) -> Head {
    Head::Named(entry.path.id().child(&returned_type_name(number)))
}
