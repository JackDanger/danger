// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The leaf: where the append-only Λ meets a state that drops (13.8).
//!
//! The tree's Δ drops a solved variable, puts last what a step binds again, and copies a reach. Λ does none of these.
//! They meet at the clause's leaf, through the label alone: **δ̂ : Λ → (Γ , Δ⋆)** sends each binder, live or dead, to the
//! label's value at its place, and a binder of Λᵍ to the present value of its entry.

use super::lambda::{self, StandsFor};
use super::walk::ClauseOver;
use crate::judge::{self, Differs};
use crate::sem::{Ask, Asked, At, Premise, Rule, Sem, Stage};
use crate::state::State;
use crate::stop::{Asking, settle};
use crate::text::{Function, PatVar};
use crate::tree::{self, Alive};
use crate::why::{Fault, Invariant, Made, Why};

/// δ̂ is made, and this is asked at the leaf, by conversion:
///
/// 1. `(p̄σ)[δ̂] ≡` the label, column by column, at Θ's types;
/// 2. `T[p̄σ][δ̂] ≡ G⋆` (at a pretype goal, T' at Λᵍ for T);
///
/// and that no written name has one value in the label and another under δ̂. A "no" is antt's own failure: the tree's
/// label and the clause's own statement, which were made apart, do not speak of one left-hand side. Nothing crosses from
/// the statement to the leaf. `st` is the leaf's state, `one` the clause as the tree has it there.
pub(super) fn to_the_leaf<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    stated: &ClauseOver<S::T>,
    st: &State<S::T>,
    one: &Alive<S::T>,
) -> Made<S, ()> {
    let lambda = &stated.state;
    let at = tree::clause(f, one.clause).at;
    let Some(all) = lambda::all_binders(lambda) else {
        return Err(lambda.broken(s, Invariant::Slots, at).into());
    };
    let mut puts = Vec::with_capacity(all.len());
    for (x, stands_for) in all {
        let value = match stands_for {
            StandsFor::Place(place) => lambda::value_at(s, st, &one.places, &place, at)?,
            StandsFor::BroughtIn(nth, dim) => match lambda::brought_in_now(st, nth, dim) {
                Some(value) => value,
                None => return Err(st.broken(s, Invariant::Slots, at).into()),
            },
        };
        puts.push((x, value));
    }
    let delta_hat = s.bind(&puts);

    // 1.
    if lambda.label.columns.len() != st.label.columns.len() {
        return Err(st.broken(s, Invariant::Slots, at).into());
    }
    for (mine, theirs) in lambda.label.columns.iter().zip(&st.label.columns) {
        let answer = (|| {
            let (mine, _) = lambda.label.read(s, *mine)?;
            let (label, ty) = st.label.read(s, *theirs)?;
            let carried = s.under(mine, &delta_hat)?;
            match ty {
                Some(ty) => judge::converts(s, carried, label, ty),
                None => judge::dims_equal(s, carried, label),
            }
        })();
        held(s, st, answer, None, at)?;
    }
    // 2.
    let answer = (|| {
        let carried = s.under_type(lambda.goal, &delta_hat)?;
        judge::types_convert(s, carried, st.goal)
    })();
    held(s, st, answer, None, at)?;
    // A written name.
    for &(name, mine) in &stated.clause.names {
        let Some(&(_, theirs)) = one.names.iter().find(|n| n.0 == name) else {
            return Err(st.broken(s, Invariant::Slots, at).into());
        };
        let answer = (|| {
            let (mine, _) = lambda.label.read(s, mine)?;
            let (label, ty) = st.label.read(s, theirs)?;
            let carried = s.under(mine, &delta_hat)?;
            match ty {
                Some(ty) => judge::converts(s, carried, label, ty),
                None => judge::dims_equal(s, carried, label),
            }
        })();
        held(s, st, answer, Some(name), at)?;
    }
    Ok(())
}

/// A conversion at the leaf: its yes passes; its "no" is antt's own failure (13.8).
fn held<S: Sem, Yes>(
    s: &mut S,
    st: &State<S::T>,
    answer: Ask<Result<Yes, Differs<S::T>>>,
    name: Option<PatVar>,
    at: At<S>,
) -> Made<S, ()> {
    let asking = || Asking {
        stage: Some(Stage::Leaf),
        ..Asking::of(Asked::new(Rule::Statement, Premise::Conversion), Vec::new())
    };
    match settle(answer, s, asking, &st.label, at)? {
        Ok(_) => Ok(()),
        Err(differs) => {
            let fault = Fault::LeafDiffers { differs, name };
            Err(st.refused(s, Why::Internal(fault), at).into())
        }
    }
}
