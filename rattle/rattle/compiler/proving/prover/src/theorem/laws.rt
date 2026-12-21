// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The goals that aren't about a function: each impl's law, and each type's `agrees` and `facts`.

use crate::Error;
use crate::generated::tactics::rule_by_shape;
use crate::theorem::remove_missing;
use antt::{Location, Module, Signature, Term};
use goals::{Library, Plan, in_any_setting, linking};
use statements::{Law, LawKind, Named, logic};

#[never_panics]
pub fn state_goals(plan: &Plan<'_>, laws: &[Law], goals: &mut Module) {
    for law in laws {
        goals.set_signature(plan.signature_of(law.subject));
        match law.kind {
            LawKind::Copy => state_copy(plan, law, goals),
            LawKind::Facts => state_facts(plan, law, goals),
            LawKind::Threads => state_rule(plan, law, goals),
            LawKind::Granted => goals.define(
                law.name.as_str(),
                Term::UniverseAboveLevel(1),
                logic("IsGranted").apply(stated(plan.krate(), law, "law")),
                Some(law.location),
            ),
            LawKind::Agrees => goals.define(
                law.name.as_str(),
                Term::Universe(1),
                stated(plan.krate(), law, "Type"),
                Some(law.location),
            ),
        }
    }
    goals.set_signature(Signature::plain());
}

#[never_panics]
fn state_copy(plan: &Plan<'_>, law: &Law, goals: &mut Module) {
    let (name, uses) = (
        format!("{}-uses", law.name.as_str()),
        plan.law_uses(law.subject),
    );
    goals.define(
        &name,
        linking("Uses"),
        plan.with_groups(uses, plan.meanings(&plan.asked_beside(law.subject), None)),
        Some(law.location),
    );

    let goal = logic("CopyGoal")
        .apply(Library::Goals.cite(plan.krate(), &name))
        .apply(stated(plan.krate(), law, "law"));
    goals.define(
        law.name.as_str(),
        in_any_setting(Term::UniverseAboveLevel(1)),
        goal,
        Some(law.location),
    );
}

#[never_panics]
fn state_facts(plan: &Plan<'_>, law: &Law, goals: &mut Module) {
    let name = format!("{}-uses", law.name.as_str());
    let meanings = plan.meanings(&plan.asked_beside(law.subject), None);
    let uses = plan.with_groups(plan.uses_for_facts(law.subject), meanings);
    goals.define(&name, linking("Uses"), uses, Some(law.location));

    let goal = logic("LawGoal")
        .apply(Library::Goals.cite(plan.krate(), &name))
        .apply(logic("facts_law").apply(stated(plan.krate(), law, "law")));
    let ty = in_any_setting(Term::UniverseAboveLevel(1));
    goals.define(law.name.as_str(), ty, goal, Some(law.location));
}

#[never_panics]
fn state_rule(plan: &Plan<'_>, law: &Law, goals: &mut Module) {
    if let Some(rule) = plan.type_rule(law.subject) {
        goals.define(
            law.name.as_str(),
            Term::UniverseAboveLevel(1),
            linking("RuleIsEarned").apply(rule),
            Some(law.location),
        );
    }
}

/// Checks each answer against its goal, whether or not anything uses the law.
#[never_panics]
pub fn cite_proofs(plan: &Plan<'_>, laws: &[Law], theorems: &mut Module) {
    let krate = plan.krate();
    for law in laws {
        theorems.set_signature(plan.signature_of(law.subject));
        let by_hand = Library::Proofs.cite(krate, &answer_to(law));
        let (claim, proof) = match law.kind {
            LawKind::Threads => {
                let Some(rule) = plan.type_rule(law.subject) else {
                    continue;
                };
                (
                    Library::Goals.cite(krate, law.name.as_str()),
                    Term::OrElse(Box::new(by_hand), Box::new(rule_by_shape(rule))),
                )
            }
            LawKind::Granted => (
                Library::Goals.cite(krate, law.name.as_str()),
                linking("by_covering")
                    .apply(stated(krate, law, "law"))
                    .apply(linking("covered")),
            ),
            LawKind::Agrees => (
                stated(krate, law, "Hidden"),
                Named::new().with("it", by_hand).into_record(),
            ),
            _ => (
                in_any_setting(Library::Goals.cite(krate, law.name.as_str())),
                by_hand,
            ),
        };
        theorems.define_opaque(law.name.as_str(), claim, proof, Some(law.location));
    }
    theorems.set_signature(Signature::plain());
}

#[never_panics]
pub fn explain_missing(mut errors: Vec<Error>, laws: &[Law]) -> Vec<Error> {
    for law in laws {
        let answer = answer_to(law);
        if law.kind == LawKind::Threads && remove_errors(&mut errors, law.location, "hlevel") {
            let text = format!(
                "this type is `Send` or `Sync`, by an impl or by its fields, and its `impl Owns` doesn't show that every thread reads it alike\nif it stays on one thread, give it a `PhantomData<*const ()>`; otherwise add `{answer} : goals.{}` to proofs/",
                law.name.as_str()
            );
            errors.push(Error::NoRule(law.location, text));
        }
        if law.kind == LawKind::Granted && remove_errors(&mut errors, law.location, "CoversRule") {
            let text =
                "this impl would let another thread have a field that its bounds don't make `Send` or `Sync`";
            errors.push(Error::NoRule(law.location, String::from(text)));
        }
        if remove_missing(&mut errors, "proofs", &answer) {
            let text = format!(
                "this impl has a law that proofs/ doesn't answer; add `{answer} : goals.{}`",
                law.name.as_str()
            );
            errors.push(Error::NoRule(law.location, text));
        }
    }
    errors
}

/// Removes what antt rejected there with this word, and says whether there was any.
#[never_panics]
pub(super) fn remove_errors(errors: &mut Vec<Error>, at: Location, word: &str) -> bool {
    let count = errors.len();
    errors.retain(|error| !is_about(error, at, word));
    errors.len() < count
}

#[never_panics]
fn is_about(error: &Error, at: Location, word: &str) -> bool {
    match error {
        Error::Antt(antt::Error::Rejected { location, message }) => {
            *location == at && message.contains(word)
        }
        _ => false,
    }
}

#[never_panics]
fn answer_to(law: &Law) -> String {
    format!("{}-by_hand", law.name.as_str())
}

#[never_panics]
fn stated(krate: &str, law: &Law, part: &str) -> Term {
    Term::global(
        &statements::Library::Contracts.path(krate),
        &format!("{}-{part}", law.name.as_str()),
    )
}
