// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits whose methods mention each other's `dyn`s, as the logic's `Generics/Groups` has them.

use super::definitions::given_binders;
use super::filling::Filling;
use super::prototype;
use crate::names::{Library, Named, logic, quote_bool, quote_index};
use crate::scope::Level;
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms};
use crate::traits::object_traits::has_clauses;
use crate::writing::{Draft, draft, draft_list};
use crate::{Error, Feature};
use antt::Term;
use types::{FunctionRef, Group, TraitRef};

impl<'a> Terms<'a> {
    /// Every trait of a group takes the same arguments.
    pub(super) fn draft_group(
        &self,
        group: &Group<'a>,
        arguments: &Filling<'a>,
        levels: &[Level],
    ) -> Draft<'a> {
        if self.is_in_group && group.has(self.item.id()) {
            return draft(logic("this_group"));
        }

        let mut all = Vec::new();
        for member in &group.traits {
            let methods = Library::Contracts.cite(member.item().path(), "dyn-methods");
            all.push(arguments.apply_to_quoted(crate::at_levels(methods, levels).apply(Term::Local(
                self.declarations,
            ))));
        }
        draft(logic("dyn_group")).apply(draft_list(all))
    }
}

/// What a `dyn` lists or promises in place of the method's prototype.
pub(super) fn method_in_group<'a>(
    is_promised: bool,
    group: Draft<'a>,
    position: usize,
    method: FunctionRef<'a>,
    index: u32,
) -> Draft<'a> {
    let rule = if is_promised {
        logic("promise_in_group")
    } else {
        logic("method_in_group")
    };
    draft(rule)
        .apply(group)
        .apply(Term::Number(position as u64))
        .apply(quote_index(index))
        .apply(Term::Number(method.outlived_by_self().len() as u64))
}

/// `Trait-dyn-methods D T..`, which has marks in place of `Self` and the trait's group.
pub(super) fn define_methods_in_group<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
) -> Result<(), Error> {
    if has_clauses(written.summaries, declared)? {
        return Err(Error::Unsupported(Feature::RecursiveDyn));
    }

    let mut terms = Terms::new(written.item)?;
    terms.is_in_group = true;
    let (binders, mut all) = (
        given_binders(declared, &mut terms, Selection::All)?,
        Vec::new(),
    );
    for method in declared.methods() {
        all.push(draft(prototype(written, declared, &mut terms, method, binders.len())?));
    }

    let members = Filling::in_definition(declared, Selection::All)?.apply_to_given(
        Library::Contracts.cite(written.item.path(), "dyn_members"),
    );
    let body = Named::new()
        .with("these-members", terms.write(members)?)
        .with(
            "this-self",
            logic("self_in_promises").apply(quote_bool(true)),
        )
        .into_lets(terms.write(draft_list(all))?);
    written.define(
        stated,
        Library::Contracts,
        "dyn-methods",
        binders,
        logic("Prototypes"),
        body,
    );
    Ok(())
}
