// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a `dyn` of a trait cites. Each definition takes the slots that the `dyn` gives.

ghost { from Rattle.statements.specs.Slots use least_path };

use super::filling::{Filling, defaults_name, is_given};
use crate::Error;
use crate::callable::{for_any_call, no_guarantee};
use crate::names::{Library, Named, logic};
use crate::scope::{Slot, Sort, Value};
use crate::stating::{Stated, Written};
use crate::terms::{Binding, Selection, Terms};
use crate::traits::object_traits::{Role, role_of};
use crate::traits::plain_methods;
use crate::writing::source;
use antt::Term;
use types::{Awaited, TraitRef};

/// `Trait-dyn_members-BOUND T..` for each bound that a `dyn` hides, and then `Trait-dyn_members T..`.
pub(super) fn define_defaults<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
    terms: &mut Terms<'a>,
    has_defaults: bool,
) -> Result<(), Error> {
    for slot in &terms.scope.slots_of(Sort::Members) {
        let name = match role_of(declared, slot) {
            Some(Role::Defaults) => defaults_name(slot),
            Some(Role::Members) if has_defaults => String::from("dyn_members"),
            _ => continue,
        };

        let binders = given_binders(declared, terms, Selection::Plain)?;
        let ty = of_bound(declared, terms, binders.len(), slot, "Members")?;
        let body = of_bound(declared, terms, binders.len(), slot, "promising_nothing")?;
        written.define(stated, Library::Contracts, &name, binders, ty, body);
    }
    Ok(())
}

/// `Trait-dyn_partial T.. members` has those members, but no method of it is total. A `dyn` promises only that.
pub(super) fn define_partial_members<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
    terms: &mut Terms<'a>,
) -> Result<(), Error> {
    let binders = given_binders(declared, terms, Selection::Plain)?;
    let (chosen, mut fields) = (binders.len(), Named::new());
    for member in &written.summaries.required(declared.id())?.ghosts {
        let name = member.name.as_str();
        fields.push(name, Term::project(Term::Local(chosen), name));
    }
    for method in plain_methods(declared) {
        let name = method.item().name();
        fields.push(
            &format!("{name}-total_if"),
            no_guarantee(method, "total_if"),
        );

        let allows = format!("{name}-allows");
        fields.push(&allows, Term::project(Term::Local(chosen), &allows));
    }
    crate::traits::generic_methods::add_marks(&mut fields, declared, "not_marked");

    let plain = Filling::in_definition(declared, Selection::Plain)?;
    let members = || Library::Contracts.cite(written.item.path(), "Members");
    let parameter = terms.write(plain.apply_to_plain(members()))?;
    let result = terms.write(plain.apply_to_plain(members()))?;
    written.define(
        stated,
        Library::Contracts,
        "dyn_partial",
        binders.with("these-members", parameter),
        result,
        fields.with("is-large", logic("large")).into_record(),
    );
    Ok(())
}

/// `Trait-always_returning` has the default members too, but each method ends without panicking. A hidden type has
/// those once its `dyn`'s tag is known to promise that.
pub(crate) fn define_returning_members<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
    terms: &mut Terms<'a>,
    (witness, parameters): (&Value<'a>, usize),
) -> Result<(), Error> {
    let (binders, mut fields) = (
        terms.bind_some(Selection::Plain, 0, parameters)?,
        Named::new(),
    );
    for member in &written.summaries.required(declared.id())?.ghosts {
        let (name, defaults) = (
            member.name.as_str(),
            terms.cite_trait(witness, "promising_nothing")?,
        );
        fields.push(name, Term::project(defaults, name));
    }
    for method in plain_methods(declared) {
        let (name, calm) = (
            method.item().name(),
            logic("panics_only_if").apply(logic("Never")),
        );
        fields.push(
            &format!("{name}-total_if"),
            for_any_call(method, logic("Trivial")),
        );
        fields.push(&format!("{name}-allows"), for_any_call(method, calm));
    }
    crate::traits::generic_methods::add_marks(&mut fields, declared, "not_marked");

    let (ty, body) = (
        terms.cite_trait(witness, "Members")?,
        fields.with("is-large", logic("large")),
    );
    written.define(
        stated,
        Library::Contracts,
        "always_returning",
        binders,
        ty,
        body.into_record(),
    );
    Ok(())
}

/// Sources come after the declarations.
pub(super) fn given_binders<'a>(
    declared: TraitRef<'a>,
    terms: &mut Terms<'a>,
    selection: Selection,
) -> Result<Named, Error> {
    let mut binders = Named::new();
    if selection.has_sources() {
        binders.push("the-declarations", logic("Declarations"));
    }

    let slots = terms.scope.slots.clone();
    for slot in slots.all() {
        if is_given(declared, slot, selection) {
            binders.push(&slot.name, terms.type_of_slot(&slots, slot, selection)?);
        }
    }
    Ok(binders)
}

/// What each of a trait's slots is in a prototype. The variables after `members` are `Self`'s and the tag.
pub(super) fn slots_at_dyn<'a>(
    declared: TraitRef<'a>,
    terms: &mut Terms<'a>,
    members: usize,
) -> Result<Named, Error> {
    let plain = Filling::in_definition(declared, Selection::All)?;
    let (slots, mut filled, mut variable) = (terms.scope.slots.clone(), Named::new(), 0usize);
    for slot in slots.all() {
        let value = match role_of(declared, slot) {
            Some(Role::Hidden | Role::Unread) => logic("self_at")
                .apply(Term::Local(members.saturating_add(1)))
                .apply(Term::Local(members.saturating_add(2))),
            Some(Role::Future(owner, it)) => dyn_future(
                terms,
                slot.sort,
                owner,
                it,
                members.saturating_add(3),
            )?,
            Some(Role::Witness) => logic("no_witness"),
            Some(Role::HiddenLifetime) => logic("no_regions").apply(Term::Number(0)),
            Some(Role::Defaults) => terms.write(plain.defaults(slot))?,
            Some(Role::Members) => Term::Local(members),
            _ => {
                variable = variable.saturating_add(1);
                Term::Local(variable)
            }
        };
        filled.push("_", value);
    }
    Ok(filled)
}

/// The `dyn` that has the bounds of the future in a slot of this sort. The earlier slots are the variables from `first` on.
fn dyn_future<'a>(
    terms: &mut Terms<'a>,
    sort: Sort,
    owner: &[u32],
    it: Awaited<'a>,
    first: usize,
) -> Result<Term, Error> {
    let mut path = owner.to_vec();
    path.push(it.bounds.index());
    let own = terms.scope.own();
    let bounds = terms.scope.follow(&path, &own)?;
    let object = terms.scope.object_for(&bounds, it)?;

    terms.binding = Binding::Curried(Selection::All, first);
    let filler = if sort == Sort::Type {
        source(&object)
    } else {
        terms.draft_by_lifetimes(&object)?
    };
    terms.write(filler)
}

/// A definition of the trait whose members are in this slot, under `depth` plain binders.
fn of_bound<'a>(
    declared: TraitRef<'a>,
    terms: &mut Terms<'a>,
    depth: usize,
    slot: &Slot,
    part: &str,
) -> Result<Term, Error>
    requires { 0 < least_path slot.now.sort }
{
    let mut earlier = Named::new();
    for value in Filling::in_definition(declared, Selection::Plain)?.first(slot.index) {
        earlier.push("_", terms.write(value)?);
    }

    terms.binding = Binding::Curried(Selection::Plain, depth);
    let own = terms.scope.own();
    let witness = terms.scope.follow(&slot.path, &own)?;
    Ok(earlier.into_lets(terms.cite_trait(&witness, part)?))
}
