// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls of `Copy`. Each gets `uses`, for a goal that needs it.
//!
//! The logic proves it of a type that is just its fields, and `proofs` gives that to the link. For a
//! type with an `impl Owns`, `law` says what the impl claims, and its crate has to prove that.
//!
//! Other crates can't see a type's private fields. So its impl of `Copy` also gets `held` and
//! `held_laws`, which list the types that showing it may go through.

use crate::data::{built_in, has_ownership, is_dyn_pointer};
use crate::names::{Library, Named, list, logic, name_of, quote_id};
use crate::scope::implicit::bounds_of;
use crate::stating::{Law, LawKind, Stated, Written};
use crate::traits::ghost_members;
use crate::{Error, Feature, tuple_id};
use antt::Term;
use base::Name;
use quote::cite;
use std::collections::{BTreeMap, BTreeSet};
use types::{
    DataRef, Head, HeadRef, ImplRef, ItemKind, ItemRef, KindRef, LangItem, Origin, PartRef,
    ProofView, TraitRef, TypeRef,
};
use walk::Preorder;

/// If this is an impl of `Copy` that has those definitions, its type.
pub fn copied_type<'a>(item: ItemRef<'a>) -> Option<DataRef<'a>> {
    let KindRef::Impl(it) = &item.kind() else {
        return None;
    };
    let HeadRef::Named(ty) = it.self_ty().head_ref() else {
        return None;
    };

    if it.trait_of()?.item().lang() == Some(LangItem::Copy)
        && has_ownership(ty.item())
        && !crate::opaque::is_opaque(item.items().get(), ty.id())
    {
        Some(ty)
    } else {
        None
    }
}

/// Whether this is an impl of `Copy` that has a `law`.
pub fn has_marker_law(item: ItemRef<'_>) -> bool {
    let Some(ty) = copied_type(item) else {
        return false;
    };

    ty.get().proof_view() == ProofView::Custom && built_in(ty.item().lang()).is_none()
}

/// Whether this is an impl of `Copy` that has `held`.
pub fn has_held_types(item: ItemRef<'_>) -> bool {
    let Some(ty) = copied_type(item) else {
        return false;
    };

    let mut has_private_field = false;
    for variant in ty.get().variants() {
        has_private_field |= variant.has_hidden_fields();
        for field in variant.fields() {
            has_private_field |= !field.is_public();
        }
    }
    has_private_field && ty.item().is_public() && is_its_fields(ty)
}

pub(crate) fn is_its_fields(ty: DataRef<'_>) -> bool {
    ty.get().proof_view() != ProofView::Custom && built_in(ty.item().lang()).is_none()
}

pub(crate) fn is_written(item: ItemRef<'_>) -> bool {
    matches!(item.get().kind(), ItemKind::Impl(it) if it.origin() == Origin::Written)
}

/// Call this once every type is stated.
pub(crate) fn state_marker(written: &Written<'_>, stated: &mut Stated) {
    let (item, id) = (written.item, written.item.id());
    let Some(ty) = copied_type(item) else {
        return;
    };

    if is_written(written.item) && !ghost_members(written.syntax).is_empty() {
        stated
            .errors
            .push((id, written.location(), Error::UnknownGhostMember));
    }

    let is_stated = !stated.errors.iter().any(|error| error.0 == ty.id());
    let uses = if is_stated
        && has_marker_law(item)
        && let KindRef::Impl(it) = &item.kind()
    {
        define_law(written, *it, ty, stated)
    } else {
        define_proofs(written, ty, is_stated, stated)
    };
    written.define(
        stated,
        Library::Contracts,
        "uses",
        Named::new(),
        logic("MarkerUses"),
        uses,
    );

    if is_stated && has_held_types(item) {
        let (held, laws) = held_types(ty);
        let law = cite("RattleGenerated", "Copying", "HeldLaw");
        for (part, item, all) in [("held", logic("DataType"), held), ("held_laws", law, laws)] {
            let listing = cite("std", "List", "List").apply(item);
            written.define(stated, Library::Contracts, part, Named::new(), listing, all);
        }
    }
}

/// The `Copy` structs, enums and tuples that a type leads to. The first list has the `DataType` of each
/// that is just its fields, and the second has what `copy_if` takes for each that has a law.
fn held_types(ty: DataRef<'_>) -> (Term, Term) {
    let mut impls = BTreeMap::new();
    for marker in ty.item().items().all() {
        if let Some(subject) = copied_type(marker) {
            impls.insert(subject.id(), marker);
        }
    }

    let (mut held, mut laws) = (logic("nil"), logic("nil"));
    let (mut seen, mut seen_impls, mut pending) = (BTreeSet::new(), Vec::new(), vec![ty]);
    while let Some(next) = pending.pop() {
        let (item, Some(marker)) = (next.item(), impls.remove(&next.id())) else {
            continue;
        };
        if item.krate() != ty.item().krate() && has_held_types(marker) {
            held = with_theirs(marker, "held", held);
            laws = with_theirs(marker, "held_laws", laws);
            continue;
        }
        if !is_its_fields(next) {
            if has_marker_law(marker)
                && copy_form(item) == "copy_if"
                && let KindRef::Impl(it) = &marker.kind()
            {
                let head = Library::Contracts.cite(item, "head");
                let bounded = bounded_positions(*it);
                let law = Term::Pair(Box::new(head), Box::new(bounded));
                laws = logic("cons").apply(law).apply(laws);
            }
            continue;
        }

        held = with_type(Library::Contracts.cite(item, "type"), held);
        for part in item.types() {
            let arity = part.children().len();
            match &part.head_ref() {
                HeadRef::Named(field) => pending.push(*field),
                HeadRef::Plain(Head::Tuple) if seen.insert(arity) => {
                    let tuple = cite("RattleDescriptions", "Tuple", "tuple_type")
                        .apply(quote_id(tuple_id(arity)))
                        .apply(Term::Number(arity as u64));
                    held = with_type(tuple, held);
                }
                _ => {}
            }
            for inner in part.inner_types(&mut seen_impls) {
                if let HeadRef::Named(field) = inner.head_ref() {
                    pending.push(field);
                }
            }
        }
    }
    (held, laws)
}

fn with_theirs(marker: ItemRef<'_>, part: &str, others: Term) -> Term {
    let theirs = Library::Contracts.cite(marker, part);
    cite("std", "List", "◌++◌").apply(theirs).apply(others)
}

fn with_type(data_type: Term, others: Term) -> Term {
    logic("cons")
        .apply(data_type.apply(logic("no_layout")))
        .apply(others)
}

/// Returns the impl's uses.
fn define_proofs(
    written: &Written<'_>,
    ty: DataRef<'_>,
    is_stated: bool,
    stated: &mut Stated,
) -> Term {
    let mut proofs = Vec::new();
    if is_stated && is_its_fields(ty) {
        let data_type = Library::Contracts.cite(ty.item(), "type");
        proofs.push(logic("proved_copy").apply(data_type.apply(logic("no_layout"))));
    }

    written.define(
        stated,
        Library::Contracts,
        "proofs",
        Named::new(),
        logic("CopyProofs"),
        list(proofs),
    );
    logic("copy_uses").apply(Library::Contracts.cite(written.item, "proofs"))
}

/// Returns the impl's uses.
fn define_law(
    written: &Written<'_>,
    implementation: ImplRef<'_>,
    ty: DataRef<'_>,
    stated: &mut Stated,
) -> Term {
    if stated.laws.iter().any(|it| it.subject == ty.id() && matches!(it.kind, LawKind::Copy)) {
        let error = Error::Unsupported(Feature::SecondCopyLaw);
        stated
            .errors
            .push((written.item.id(), written.location(), error));
    }

    let subject = ty.item();
    let condition = logic(copy_form(subject))
        .apply(Library::Contracts.cite(subject, "head"))
        .apply(bounded_positions(implementation));

    let law = Named::new()
        .with(
            "id",
            Term::project(Library::Contracts.cite(subject, "head"), "id"),
        )
        .with("owns", Library::Contracts.cite(subject, "ownership"))
        .with("condition", condition);
    written.define(
        stated,
        Library::Contracts,
        "law",
        Named::new(),
        logic("CopyLaw"),
        law.into_record(),
    );

    stated.laws.push(Law {
        subject: ty.id(),
        name: Name::new(&name_of(written.item.path())),
        kind: LawKind::Copy,
        location: written.location(),
    });
    list(vec![
        logic("copy_law_use").apply(Library::Contracts.cite(written.item, "law"))
    ])
}

fn copy_form(subject: ItemRef<'_>) -> &'static str {
    match subject.lang() {
        Some(LangItem::Table) => "copy_table",
        lang if is_dyn_pointer(lang) => "copy_dyn",
        _ => "copy_if",
    }
}

/// Those of the type's arguments that the impl bounds by `Copy`, counting its lifetimes first. A law
/// ignores any other bound, and so claims more than the impl does.
fn bounded_positions(implementation: ImplRef<'_>) -> Term {
    let (lifetimes, mut positions) = (implementation.self_ty().lifetimes(), Vec::new());
    for position in bounded_arguments(implementation, LangItem::Copy) {
        positions.push(Term::Number(lifetimes.len().saturating_add(position) as u64));
    }
    list(positions)
}

/// The same for any trait, not counting its lifetimes.
pub fn bounded_arguments(implementation: ImplRef<'_>, lang: LangItem) -> Vec<usize> {
    let mut positions = Vec::new();
    for (position, argument) in implementation.self_ty().children().enumerate() {
        if let Head::Parameter(index) = argument.head()
            && is_bounded(implementation.item(), index, lang)
        {
            positions.push(position);
        }
    }
    positions
}

pub(crate) fn is_bounded(item: ItemRef<'_>, index: u32, lang: LangItem) -> bool {
    for bound in bounds_of(item) {
        if is_bound_on(bound, index, lang) {
            return true;
        }
    }
    false
}

/// Whether one of an item's bounds says that its parameter `index` has this trait.
fn is_bound_on(bound: TypeRef<'_>, index: u32, lang: LangItem) -> bool {
    trait_on(bound, index).is_some_and(|of| implies(of, lang))
}

/// The bound's trait, if its `Self` is this parameter.
fn trait_on<'a>(bound: TypeRef<'a>, index: u32) -> Option<TraitRef<'a>> {
    match (bound.head_ref(), bound.children().next()?.head()) {
        (HeadRef::Bound { of, .. }, Head::Parameter(subject)) if subject == index => Some(of),
        _ => None,
    }
}

/// Whether a trait is this one, or has it among its supertraits or theirs.
pub(crate) fn implies(of: TraitRef<'_>, lang: LangItem) -> bool {
    let mut walk = Preorder::new(of);
    while let Some(of) = walk.next() {
        if of.item().lang() == Some(lang) {
            return true;
        }
        for part in &of.parts() {
            if let PartRef::Witness(bound) = part
                && let Some(supertrait) = trait_on(bound.ty, 0)
            {
                walk.push(supertrait);
            }
        }
    }
    false
}
