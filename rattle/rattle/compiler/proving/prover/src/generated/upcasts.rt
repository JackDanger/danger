// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proves the upcasts between trait objects, which have no typed body.

use super::{Debt, Owed, Wanted, generators_part, goals_of, upcasts_part};
use antt::{Module, Term};
use base::{ItemId, Name};
use elaborate::Elaborated;
use goals::{Library, Plan};
use std::collections::BTreeMap;

#[never_panics]
pub fn prove_upcasts(
    plan: &Plan<'_>,
    item: &Elaborated,
    wanted: &BTreeMap<ItemId, Vec<Wanted<'_>>>,
    needs: &mut Module,
    theorems: &mut BTreeMap<String, Term>,
    debts: &mut Vec<Debt>,
) {
    for own in item.items() {
        if !own.is_upcast() {
            continue;
        }
        for it in goals_of(wanted, own.id()) {
            match proof_terms::prove_upcast(&it.function, it.callee.function) {
                Ok(proof) => {
                    theorems.insert(it.goal.clone(), add_upcast(plan, it, proof, needs));
                }
                Err(reason) => {
                    if let Some(location) = it.location {
                        debts.push(Debt {
                            name: Name::new(it.function.name()),
                            goal: Name::new(it.goal.as_str()),
                            location,
                            advice: Vec::new(),
                            owed: Owed::WholeProof(location, reason),
                            is_lenient: false,
                            lacks_bound: false,
                            doubt: None,
                            lemmas: Vec::new(),
                        });
                    }
                }
            }
        }
    }
}

/// Gives its theorem. Only antt can tell whether a clause's `self` computes away, so such a proof gets a
/// location of its own.
#[never_panics]
fn add_upcast(plan: &Plan<'_>, it: &Wanted<'_>, proof: Term, needs: &mut Module) -> Term {
    let location = match it.location {
        Some(start) if proof_terms::may_read_self(plan.summaries(), it.callee.function) => Some(
            upcasts_part(start),
        ),
        Some(start) => Some(generators_part(start)),
        None => None,
    };
    let goal = goals::in_any_setting(Library::Goals.cite(plan.krate(), &it.goal));
    let name = format!("{}-lemma", it.goal);

    needs.set_signature(plan.signature_of(it.function.id()));
    let ty = plan.for_any(&plan.opaque_below(it.function.id()), goal);
    needs.define_opaque(&name, ty, proof, location);
    Library::Needs.cite(plan.krate(), &name)
}
