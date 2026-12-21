// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ghost parameters that a declaration takes.

use crate::Written;
use crate::terms::{call, generated, record, variable, word};
use crate::traits::ghost_members;
use antt::Term;
use types::DataRef;

/// Binds each member that has a type and no value, and then the record of them, like `Queue-ghosts`.
pub(super) fn over_ghosts(written: Written<'_>, owns: Written<'_>, mut declaration: Term) -> Term {
    let has_levels = !written.item.generics().levels().is_empty();
    let (mut predicates, mut binders) = (Vec::new(), Vec::new());
    for it in ghost_members(owns.syntax) {
        if let Some(ty) = it.ty {
            let binder = format!("{}-predicate", it.name);
            predicates.push((it.name, predicate(owns.snippet(ty), &binder, has_levels)));
            binders.push(binder);
        }
    }

    if binders.is_empty() {
        return declaration;
    }
    declaration = with_raised(written, owns, has_levels, declaration);

    let all = call(
        word("of_type"),
        vec![
            generated(written.item, &["types"], "Ghosts"),
            record(predicates),
        ],
    );
    declaration = Term::let_in(&format!("{}-ghosts", written.item.name()), all, declaration);
    for binder in binders.iter().rev() {
        declaration = word("over_predicate").apply(Term::lambda(binder, declaration));
    }
    declaration
}

/// Binds each ghost parameter of a type in the fields, and then the record of them.
pub(super) fn over_held(
    name: &str,
    source: DataRef<'_>,
    parameters: &[&str],
    inside: Term,
) -> Term {
    let mut predicates = Vec::new();
    for parameter in parameters {
        predicates.push((*parameter, variable(&format!("{name}-{parameter}"))));
    }
    let all = call(
        word("of_type"),
        vec![
            generated(source.item(), &["types"], "Ghosts"),
            record(predicates)
        ],
    );

    let mut declaration = Term::let_in(name, all, inside);
    for parameter in parameters.iter().rev() {
        declaration = word("over_predicate").apply(Term::lambda(
            &format!("{name}-{parameter}"),
            declaration,
        ));
    }
    declaration
}

pub(super) fn predicate(ty: Term, binder: &str, has_levels: bool) -> Term {
    if has_levels {
        return variable(binder);
    }
    call(word("of_type"), vec![ty, variable(binder)])
}

fn with_raised(written: Written<'_>, owns: Written<'_>, has_levels: bool, inside: Term) -> Term {
    if has_levels {
        return Term::let_in("_", are_raised(written, owns), inside);
    }
    inside
}

/// With further levels, a clause sees them as they are written, and a name has them at the logic's level.
fn are_raised(written: Written<'_>, owns: Written<'_>) -> Term {
    let (mut given, mut raised, mut binders) = (Vec::new(), Vec::new(), Vec::new());
    for it in ghost_members(owns.syntax) {
        if let Some(ty) = it.ty {
            let binder = format!("{}-written", it.name);
            given.push((it.name, variable(&binder)));
            raised.push((it.name, word("raised_predicate").apply(variable(&binder))));
            binders.push((binder, owns.snippet(ty)));
        }
    }

    let mut claim = call(
        word("AreSame"),
        vec![
            generated(written.item, &["contracts"], "raised").apply(record(given)),
            record(raised),
        ],
    );
    let mut proof = word("refl");
    for (binder, ty) in binders.into_iter().rev() {
        claim = Term::pi(&binder, ty, claim);
        proof = Term::lambda("_", proof);
    }
    call(word("of_type"), vec![claim, proof])
}
