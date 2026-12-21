// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's members, taken apart into what a bound on a generic method can quantify over.

use super::generic_methods::{has_picked_ghosts, markable_methods};
use super::{Member, ghost_binders, plain_methods};
use crate::Error;
use crate::callable::method_arguments;
use crate::names::{Library, Named, list, logic};
use crate::scope::implicit::at_levels;
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms};
use antt::Term;
use types::TraitRef;

/// `Trait-only-conditions` has when each method ends or panics, and `Trait-only-ghosts` has the rest.
/// `Trait-at-ghosts` puts the two together again, with the default for each ghost member that isn't picked.
pub(super) fn define_parts<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
    terms: &mut Terms<'a>,
    ghosts: &[Member<'_>],
) -> Result<(), Error> {
    let binders = terms.bind(Selection::Plain, 0)?;
    let last = binders.len().saturating_sub(1);
    let at = terms.scope.own();
    let own = |part: &str, count: usize| {
        let mut term = at_levels(
            Library::Contracts.cite(written.item.path(), part),
            &at.levels,
        );
        for variable in 0..count {
            term = term.apply(Term::Local(variable));
        }
        term
    };

    let (mut conditions, mut methods) = (Named::new().into_record(), plain_methods(declared));
    for method in markable_methods(declared).iter().rev() {
        let field = format!("{}-allows", method.item().name());
        let member = Term::project(Term::Local(last), &field);
        conditions = Term::pair(logic("generic_conditions").apply(member), conditions);
    }
    while let Some(method) = methods.pop() {
        let name = method.item().name();
        let ends = Term::project(Term::Local(last), &format!("{name}-total_if"));
        let allows = Term::project(Term::Local(last), &format!("{name}-allows"));
        conditions = Term::pair(Term::pair(ends, allows), conditions);
    }
    let predicate = logic("as_predicate")
        .apply(method_types(declared, terms)?)
        .apply(conditions);
    let ty = logic("SmallPredicate");
    written.define(
        stated,
        Library::Contracts,
        "only-conditions",
        binders,
        ty,
        predicate,
    );

    let picked = ghosts
        .split_at(if has_picked_ghosts(declared) {
            ghosts.len()
        } else {
            0
        })
        .0;
    let mut kept = Named::new();
    for member in picked {
        kept.push(member.name, Term::project(Term::Local(last), member.name));
    }
    let count = last.saturating_add(1);
    kept.push("to-ask", Term::lambda("_", Term::Local(count)));
    written.define(
        stated,
        Library::Contracts,
        "only-ghosts",
        terms.bind(Selection::Plain, 0)?,
        small_part(
            written,
            declared,
            terms,
            picked,
            own("only-conditions", count),
        )?,
        kept.into_record(),
    );

    let mut members = Named::new();
    for member in ghosts {
        let from = if has_picked_ghosts(declared) {
            Term::Local(count)
        } else {
            own("promising_nothing", last)
        };
        members.push(member.name, Term::project(from, member.name));
    }
    let mut earlier = 0usize;
    for method in &plain_methods(declared) {
        for (keyword, field) in [("total_if", "0"), ("allows", "1")] {
            let name = format!("{}-{keyword}", method.item().name());
            members.push(&name, condition(count, earlier, field));
        }
        earlier = earlier.saturating_add(1);
    }
    for method in &markable_methods(declared) {
        let name = method.item().name();
        let allows = logic("only_doing").apply(condition(count, earlier, "1"));
        members.push(&format!("{name}-total_if"), logic("not_marked"));
        members.push(&format!("{name}-allows"), allows);
        earlier = earlier.saturating_add(1);
    }
    let conditions = logic("conditions_in")
        .apply(method_types(declared, terms)?)
        .apply(Term::Local(last))
        .apply(Term::project(Term::Local(count), "to-ask"));

    let parameters = terms.scope.slots().len().saturating_sub(1);
    let binders = terms
        .bind_some(Selection::Plain, 0, parameters)?
        .with("_", logic("SmallPredicate"))
        .with(
            "_",
            small_part(written, declared, terms, picked, Term::Local(last))?,
        );
    written.define(
        stated,
        Library::Contracts,
        "at-ghosts",
        binders,
        own("Members", last),
        Term::let_in(
            "these-conditions",
            conditions,
            members.with("is-large", logic("large")).into_record(),
        ),
    );
    Ok(())
}

/// One of the two conditions of the method that follows `earlier` others. They are bound after the ghosts.
fn condition(ghosts: usize, earlier: usize, field: &str) -> Term {
    let mut rest = Term::Local(ghosts.saturating_add(1));
    for _ in 0..earlier {
        rest = Term::project(rest, "1");
    }
    Term::project(Term::project(rest, "0"), field)
}

fn small_part<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    terms: &mut Terms<'a>,
    ghosts: &[Member<'_>],
    predicate: Term,
) -> Result<Term, Error> {
    let asking = logic("Asking")
        .apply(method_types(declared, terms)?)
        .apply(predicate);
    let fields = ghost_binders(written, ghosts, Named::new())?.with("to-ask", asking);
    Ok(Term::Telescope(Box::new(fields.into_fields())))
}

fn method_types<'a>(declared: TraitRef<'a>, terms: &mut Terms<'a>) -> Result<Term, Error> {
    let mut each = Vec::new();
    for method in plain_methods(declared) {
        let (at, mut types) = (
            method_arguments(method.item(), terms.scope.own()),
            Vec::new(),
        );
        for parameter in terms.signature(method, &at)?.into_iter().skip(1) {
            types.push(terms.value_type(&parameter)?);
        }
        each.push(list(types));
    }
    for _ in &markable_methods(declared) {
        each.push(list(Vec::new()));
    }
    Ok(list(each))
}
