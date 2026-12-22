// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants that impls' tables hold, and the functions that read them.

use super::as_function;
use antt::{Location, Signature, Term};
use base::ItemId;
use goals::{Callee, Declared, Library, Plan, Planned, Values, linking, of_holding};
use statements::{Scope, Stated, Summaries, logic};
use types::{ClosedItems, Initializer, Item, ItemRef, KindRef, Lifetime, Owner, TypeRef};

/// What is known of one that is in a static.
#[derive(Drop)]
pub(super) struct Held {
    pub(super) id: ItemId,
    model: Option<Term>,
    pub(super) is_proved: bool,
}

/// A trait's constant is read by a function like a `final` one. An impl's has its own too, unless it is a scalar.
/// So does an inherent constant that forwards a trait's.
#[never_panics]
pub(super) fn function_for(item: ItemRef<'_>) -> Option<Item> {
    let (KindRef::Const(_), (owner, initializer)) = (item.kind(), item.get().constant()?) else {
        return None;
    };
    let as_owned = match (owner, initializer) {
        (Owner::Trait(id, _), _) if item.as_trait_constant().is_some() => Owner::Final(id),
        (Owner::Impl(_), Initializer::Written)
            if is_in_static(item) && !has_lifetime(item.constant_type()?) => Owner::Module,
        (Owner::Impl(_), Initializer::Forwarded(other, _))
            if !item.items().get().is_in_table(owner)
                && item.items().find(other)?.as_trait_constant().is_some() => owner,
        _ => return None,
    };
    let mut function = as_function(item.get(), as_owned, item.get().constant_ty()?)?;
    function.set_constant(owner, initializer);
    Some(function)
}

/// Whether it is an impl's value of a stated constant, or the default, and doesn't come from a parameter.
#[never_panics]
pub(super) fn is_in_static(item: ItemRef<'_>) -> bool {
    let Some((owner, initializer)) = item.get().constant() else {
        return false;
    };
    match (owner, initializer) {
        (_, Initializer::Required) => false,
        (Owner::Trait(..), _) => item.as_trait_constant().is_some(),
        (_, Initializer::Parameter(_) | Initializer::Forwarded(..)) => false,
        (Owner::Impl(id), _) => declared_by(item.items(), id, item.name()).is_some(),
        _ => false,
    }
}

/// Other than `'static`.
#[never_panics]
fn has_lifetime(ty: TypeRef<'_>) -> bool {
    let mut pending = vec![ty];
    while let Some(part) = pending.pop() {
        if part
            .lifetimes()
            .iter()
            .any(|it| !matches!(it, Lifetime::Static))
        {
            return true;
        }
        for child in part.children() {
            pending.push(child);
        }
    }
    false
}

#[never_panics]
fn declared_by<'a>(
    items: ClosedItems<'a>,
    implementation: ItemId,
    name: &str,
) -> Option<types::ConstantRef<'a>> {
    let KindRef::Impl(it) = items.find(implementation)?.kind() else {
        return None;
    };
    items
        .find(it.trait_of()?.id().child(name))?
        .as_trait_constant()
}

#[never_panics]
pub(super) fn find(values: Values<'_>, own: &[ItemId]) -> Vec<Held> {
    let mut all = Vec::new();
    for &id in own {
        if let Some(item) = values.items.find(id)
            && is_in_static(item)
        {
            let model = model_of(values, item);
            let is_proved = model.is_some()
                && values.is_readable(lower::value_id(id))
                && item.generics().levels().is_empty();
            all.push(Held {
                id,
                model,
                is_proved,
            });
        }
    }
    all
}

#[never_panics]
fn model_of(values: Values<'_>, item: ItemRef<'_>) -> Option<Term> {
    let (held_in, mut scope) = (lower::value_id(item.id()), Scope::new(item).ok()?);
    let own = scope.own();
    let ty = scope.evaluate(item.constant_type()?, &own).ok()?;
    values.model_as(&mut scope, ty, held_in, &values.value_in(held_in)?)
}

/// An impl's member is read from this model. It is opaque unless the static's goal checks it.
#[never_panics]
pub(super) fn state(
    held: Held,
    item: ItemRef<'_>,
    location: Location,
    summaries: &mut Summaries,
    stated: &mut Stated,
) -> Result<(), statements::Error> {
    let Held {
        model,
        is_proved,
        ..
    } = held;
    let (name, ty) = (
        statements::part_name(item.path(), statements::MODEL),
        quote::cite("RattleOwnership", "Model", "Model"),
    );
    stated.contracts.set_signature(Signature::plain());
    match model.filter(|_| is_proved) {
        Some(model) => stated.contracts.define(&name, ty, model, Some(location)),
        None => {
            let any = logic("constant_elements").apply(quote::nil());
            stated
                .contracts
                .define_opaque(&name, ty, any, Some(location))
        }
    }
    statements::state_held(item, is_proved, summaries, stated)
}

#[never_panics]
pub fn add_held(plan: &mut Plan<'_>) {
    for item in plan.closed().all() {
        if statements::cite_held(plan.summaries(), item).is_some() {
            plan.held.insert(lower::value_id(item.id()), item);
        }
    }
}

/// The proof of such a static's goal.
#[never_panics]
pub fn prove_static(plan: &Plan<'_>, it: &Declared) -> Option<Term> {
    let variable = |name: &str| Term::Variable(base::Name::new(name));
    let givens = of_holding("only_uses")
        .apply(variable("basics"))
        .apply(variable("callees"))
        .apply(Library::Goals.cite(plan.krate(), &format!("{}-uses", it.name())))
        .apply(variable("hold"));

    let is_wide = plan.has_negative_word(it.id());
    let mut proof = of_holding(if is_wide {
        "holds_it_if_wide"
    } else {
        "holds_it"
    })
    .apply(givens)
    .apply(it.mir())
    .apply(plan.holding(it.id())?)
    .apply(plan.reading(it.id())?)
    .apply(linking("refl"))
    .apply(linking("refl"));
    if is_wide {
        proof = proof.apply(linking("refl"));
    }
    proof = proof.apply(Term::lambda("_", linking("refl")));

    let builtins = Term::project(Term::project(variable("basics"), "runtime"), "builtins");
    proof = Term::LetInstance(Box::new(builtins), Box::new(proof));
    for name in ["hold", "callees", "basics"] {
        proof = Term::lambda(name, proof);
    }
    Some(proof)
}

/// The proof of the goal of a function that reads a table.
#[never_panics]
pub fn prove_reader(function: &Planned, callee: &Callee<'_>) -> Term {
    let proofs = base::ItemPath::root("RattleChecker").child("Proofs");
    let fits = Term::pair(linking("refl"), linking("refl"));
    let computes = Term::lambda("_", Term::lambda("_", linking("refl")));
    Term::global(&proofs.child("Constants").child("Tables"), "reader_holds")
        .apply(function.cite(Library::Goals, "uses"))
        .apply(function.cite(Library::Src, ""))
        .apply(callee.summary.library().cite(callee.item(), "contract"))
        .apply(Term::lambda("_", fits))
        .apply(Term::lambda("_", computes))
}
