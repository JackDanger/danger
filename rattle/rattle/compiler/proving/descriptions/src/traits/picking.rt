// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's members, put together from what a bound on a generic method can quantify over.

use super::{Declared, ending_with, hiding_members, method_arguments, own_members, with_last};
use crate::generics::Generics;
use crate::generics::picked::{is_generic_method, markable_methods};
use crate::terms::{call, lambdas, list, record, variable, word};
use crate::{Error, Written};
use antt::Term;
use types::{FunctionRef, GhostMembers, LangItem, TraitRef};

/// Whether a generic method is stated at any ghost members of its own bound on this trait. Those of the
/// other traits can't be data and laws, so it is stated at their defaults.
pub fn has_picked_ghosts(of: TraitRef<'_>) -> bool {
    let declared = of.get();
    of.ghosts() != GhostMembers::Absent
        && !declared.is_marker()
        && !declared.is_unsafe()
        && !matches!(
            of.item().lang(),
            Some(LangItem::Drop | LangItem::Fn | LangItem::FnMut | LangItem::FnOnce)
        )
}

/// Whether a generic method may have a bound on this trait.
pub fn can_be_picked(of: TraitRef<'_>, ghosts: &[Declared<'_>]) -> bool {
    (has_picked_ghosts(of) || ghosts.iter().all(|it| it.default.is_some()))
        && !of.get().has_family()
}

/// From a trait's members to a record of just its ghost members, which is all that a clause sees.
pub fn describe_only_ghosts<'a>(
    written: Written<'a>,
    of: TraitRef<'_>,
    ghosts: &[Declared<'a>],
) -> Result<(Term, Term), Error> {
    let (mut generics, witness) = Generics::of_trait(of)?;
    let seen = ghosts_type(written, ghosts, word("⊤"))?;
    let ty = Term::pi("_", own_members(&mut generics, &witness)?, seen);
    let fields = ending_with(each_ghost(ghosts), "to-ask", record(Vec::new()));
    Ok(generics.into_function(ty, Term::lambda("these-members", Term::Record(fields))))
}

/// From a predicate that says when each method ends or panics, and the ghost members that are picked.
/// Of its own generic methods, that says only what they may do.
pub fn describe_at_ghosts<'a>(
    written: Written<'a>,
    of: TraitRef<'_>,
    ghosts: &[Declared<'a>],
) -> Result<(Term, Term), Error> {
    let (mut generics, witness) = Generics::of_trait(of)?;
    let asking = call(
        word("Asking"),
        vec![method_types(&mut generics, of)?, variable("this-predicate")],
    );
    let picked = if has_picked_ghosts(of) {
        ghosts_type(written, ghosts, asking)?
    } else {
        ghosts_type(written, &[], asking)?
    };
    let ty = Term::pi(
        "this-predicate",
        word("SmallPredicate"),
        Term::pi("_", picked, own_members(&mut generics, &witness)?),
    );

    let (mut members, mut earlier) = (each_ghost(ghosts), 0usize);
    for method in &plain_methods(of) {
        for (keyword, field) in [("total_if", "0"), ("allows", "1")] {
            let name = format!("{}-{keyword}", method.item().name());
            members.push((name, condition(earlier, field)));
        }
        earlier = earlier.saturating_add(1);
    }
    for method in &markable_methods(of) {
        let (name, effects) = (method.item().name(), condition(earlier, "1"));
        members.push((format!("{name}-total_if"), word("not_marked")));
        members.push((format!("{name}-allows"), word("only_doing").apply(effects)));
        earlier = earlier.saturating_add(1);
    }
    let mut body = Term::Record(with_last(members, word("large")));
    if !has_picked_ghosts(of) {
        let mut arguments = generics.own.clone();
        arguments.values.pop();
        let defaults = generics.values.of_trait(&arguments, &witness, "-defaults")?;
        body = Term::let_in("these-members", word("given").apply(defaults), body);
    }

    let conditions = call(
        word("conditions_in"),
        vec![
            method_types(&mut generics, of)?,
            variable("this-predicate"),
            Term::project(variable("these-members"), "to-ask"),
        ],
    );
    body = Term::let_in("these-conditions", conditions, body);
    Ok(generics.into_function(ty, lambdas(&["this-predicate", "these-members"], body)))
}

/// One of the two conditions of the method that follows `earlier` others.
fn condition(earlier: usize, field: &str) -> Term {
    let mut rest = variable("these-conditions");
    for _ in 0..earlier {
        rest = Term::project(rest, "1");
    }
    Term::project(Term::project(rest, "0"), field)
}

fn plain_methods<'a>(of: TraitRef<'a>) -> Vec<FunctionRef<'a>> {
    let mut methods = of.methods();
    methods.retain(|method| !is_generic_method(method.item()) && !method.is_supplied());
    methods
}

fn method_types<'a>(generics: &mut Generics<'a>, of: TraitRef<'a>) -> Result<Term, Error> {
    let mut each = Vec::new();
    for method in plain_methods(of) {
        let (at, mut types) = (method_arguments(generics, method), Vec::new());
        for ty in method.signature().parameters() {
            types.push(Term::project(generics.values.written_type(ty, &at)?, "Value"));
        }
        each.push(list(types));
    }
    for _ in &markable_methods(of) {
        each.push(list(Vec::new()));
    }
    Ok(list(each))
}

fn ghosts_type<'a>(
    written: Written<'a>,
    ghosts: &[Declared<'a>],
    last: Term,
) -> Result<Term, Error> {
    let (mut declared, mut rest) = (Vec::new(), ghosts);
    while let [member, later @ ..] = rest {
        declared.push((
            String::from(member.name),
            hiding_members(rest, member.type_in(written)?),
        ));
        rest = later;
    }
    Ok(Term::Telescope(ending_with(declared, "to-ask", last)))
}

fn each_ghost(ghosts: &[Declared<'_>]) -> Vec<(String, Term)> {
    let mut each = Vec::new();
    for member in ghosts {
        each.push((
            String::from(member.name),
            Term::project(variable("these-members"), member.name),
        ));
    }
    each
}
