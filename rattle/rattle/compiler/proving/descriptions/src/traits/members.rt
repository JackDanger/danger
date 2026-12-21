// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's record of members. A description uses the one that the statement declares, so that a clause can
//! pass a bound's members whole. antt checks that it has the same fields as the source.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use super::{Declared, at_own_variables, hiding_members, no_guarantees, signature_of, with_last};
use crate::clauses::Clauses;
use crate::generics::Generics;
use crate::generics::picked::{is_generic_method, is_markable};
use crate::terms::{generated, variable, word};
use crate::values::Value;
use crate::{Error, Written};
use antt::Term;
use types::{FunctionRef, TraitRef};

/// No method can have this name.
pub const WRITTEN_MEMBERS: &str = "-self-members";

/// The type and the body of a function from a trait's generics to those fields. It is a definition of its
/// own, so that the statement can't fill in a blank.
pub fn describe_members<'a>(
    written: Written<'a>,
    of: TraitRef<'a>,
    ghosts: &[Declared<'a>],
    methods: &[(Written<'a>, FunctionRef<'a>)],
) -> Result<(Term, Term), Error>
    panics_only_if { AnttMayPanic }
{
    let (mut generics, witness) = Generics::of_trait(of)?;

    let mut fields = Vec::new();
    for (index, member) in ghosts.iter().enumerate() {
        let later = ghosts.get(index..).ok_or(Error::NoPlace)?;
        fields.push((
            String::from(member.name),
            hiding_members(later, member.type_in(written)?),
        ));
    }

    for (index, &(method, function)) in methods.iter().enumerate() {
        if is_generic_method(method.item) || function.is_supplied() {
            continue;
        }
        let clauses = Clauses::new(method, function)?;
        for (keyword, sort) in [("total_if", "ConditionOn"), ("allows", "LimitOn")] {
            let signature = signature_of(&mut generics, &clauses, (of, index), &witness)?;
            fields.push((
                format!("{}-{keyword}", method.item.name()),
                word(sort).apply(signature),
            ));
        }
    }

    for &(method, function) in methods {
        if is_markable(of, function) {
            for keyword in ["total_if", "allows"] {
                let name = format!("{}-{keyword}", method.item.name());
                fields.push((name, word("IfMarked")));
            }
        }
    }

    let record = Term::Telescope(with_last(fields, word("Large")));
    Ok(generics.into_function(Term::UniverseAboveLevel(1), record))
}

/// The statement's record. `witness` is the trait's own, which is its last argument.
pub(super) fn as_declared<'a>(
    written: Written<'a>,
    of: TraitRef<'a>,
    generics: &mut Generics<'a>,
    witness: &Value<'a>,
    ghosts: &[&str],
) -> Result<Term, Error> {
    let mut arguments = generics.own.clone();
    arguments.values.pop();

    let described = generics
        .values
        .of_trait(&arguments, witness, WRITTEN_MEMBERS)?;

    // The two have the same fields, so this choice changes no meaning.
    if !written.choices.derived.contains_key(&written.item.id()) {
        return Ok(described);
    }

    let declared = at_own_variables(written, generated(written.item, &["contracts"], "Members"))?;
    Ok(
        word("standing_for")
            .apply(described)
            .apply(declared)
            .apply(copying(of, ghosts))
            .apply(copying(of, ghosts))
            .apply(Term::lambda("_", word("refl")))
            .apply(Term::lambda("_", word("refl"))),
    )
}

fn copying(of: TraitRef<'_>, ghosts: &[&str]) -> Term {
    let mut fields = Vec::new();
    for name in ghosts {
        fields.push(copied(name));
    }
    for (name, _) in &no_guarantees(of) {
        fields.push(copied(name));
    }
    Term::lambda(
        "these-members",
        Term::Record(with_last(fields, word("large"))),
    )
}

fn copied(name: &str) -> (String, Term) {
    (
        String::from(name),
        Term::project(variable("these-members"), name),
    )
}
