// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a crate's statics and thread locals start as they are described.
//!
//! Its theorem assumes that, so with a wrong description it could claim anything. The verdict checks it
//! again, but a library has no verdict.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::Theorem;
use crate::hiding::Hiding;
use crate::select::Selected;
use crate::verdict::staged::{quote_limits, target};
use antt::{Location, Module, Project, Term};
use base::{ItemId, ItemPath, Name, Span};
use goals::{Library, Plan, linking};
use limits::CompilationConfig;
use mir::Declaration;
use quote::quote_id;

#[never_panics]
fn start_name(id: ItemId) -> String {
    format!("start-{:016x}", id.to_bits())
}

#[never_panics]
fn claims_path(krate: &str) -> ItemPath {
    Library::Link.path(krate).child("claims")
}

/// Exports an `OfStart` for each one, since the type check can't supply a hidden part.
pub fn add_starts(
    plan: &Plan<'_>,
    selected: &Selected<'_, '_>,
    hiding: &mut Hiding,
    project: &mut Project,
)
    panics_only_if { AnttMayPanic }
{
    let (mut starts, mut ids) = (statements::module_for_any_target(), Vec::new());
    for it in &selected.statics {
        let start = guards("static_start").apply(plan.static_item(it));
        starts.define(&start_name(it.id()), guards("Start"), start, None);
        ids.push(it.id());
    }
    for it in &selected.thread_locals {
        let start = guards("local_start")
            .apply(quote_id(it.id()))
            .apply(it.mir())
            .apply(plan.local_item(it.id(), it.name()));
        starts.define(&start_name(it.id()), guards("Start"), start, None);
        ids.push(it.id());
    }

    let library = Library::Link.path(plan.krate()).child("starts");
    hiding.add(project, library.clone(), starts);

    let mut claims = statements::module_for_any_target();
    for id in &ids {
        let name = start_name(*id);
        let holds = Term::Local(0).apply(Term::global(&library, &name));
        let claim = hiding.for_any_parts(&library, &name, guards("Large"), holds);
        claims.define(&name, guards("OfStart"), Term::lambda("Holds", claim), None);
    }
    project.add_module(claims_path(plan.krate()), claims);
    project.export(&claims_path(plan.krate()));
}

/// These checks take layouts, so they go with the crate's type check. A failed one has the crate's
/// `number` for its file, and one more than its declaration's index for its offset.
#[never_panics]
pub fn check_starts(
    theorem: &Theorem,
    number: u32,
    limits: CompilationConfig,
    typing: &mut Module,
) {
    let (place, mut offset) = (theorem.place(), 0u32);

    for it in theorem.mir.declarations() {
        offset = offset.saturating_add(1);
        if !matches!(
            it.item().get(),
            Declaration::Static(_) | Declaration::ThreadLocal(_)
        ) {
            continue;
        }

        let name = start_name(it.id());
        let is_right = guards("IsAsDescribed")
            .apply(target())
            .apply(quote_limits(limits))
            .apply(place.cite(theorem.code_library(), "code"))
            .apply(place.cite(Library::Typing, "headers"));
        let statement = Term::global(&claims_path(place.krate), &name).apply(is_right);
        let location = Location::new(number, Span::new(offset, 0));
        typing.define_opaque(
            &name,
            crate::target::for_the_build(statement),
            Term::lambda("_", linking("refl")),
            Some(location),
        );
    }
}

/// The item whose check failed at this location, if it is one of those.
#[never_panics]
pub fn misdescribed(theorem: &Theorem, location: Location) -> Option<Name> {
    let index = location.span().start().checked_sub(1)?;
    Some(
        theorem
            .mir
            .declarations()
            .get(index as usize)?
            .name()
            .clone(),
    )
}

#[never_panics]
fn guards(name: &str) -> Term {
    quote::cite("RattleGenerated", "Guards", name)
}
