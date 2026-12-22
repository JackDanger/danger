// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The logic's invariant sees a type parameter's models, where a goal's sees its values.
//!
//! The goal `X-is_parametric` says that the two agree. Unless `Invariants.antt` answers it, they have to
//! compute to the same claim.

use crate::{Library, Plan};
use antt::Term;
use statements::{Named, apply_all, logic, part_name};
use types::{DataRef, KindRef, Parameter};

impl<'a> Plan<'a> {
    /// It is `None` unless the type has a type parameter and an invariant, which its name doesn't keep. An
    /// associated type in a field counts as a parameter.
    pub fn parametric_name(&self, ty: DataRef<'_>) -> Option<String> {
        self.summaries().of_type(ty.id())?;
        if ty.get().keeps_invariants() {
            return None;
        }
        if statements::type_parameters(ty).is_empty() {
            return None;
        }

        let item = ty.item();
        let name = part_name(item.path(), "is_parametric");
        Some(if item.krate() == self.krate() {
            name
        } else {
            format!("{}-{name}", item.krate())
        })
    }

    /// This crate's types that have that goal.
    pub fn own_parametric_types(&self) -> Vec<DataRef<'a>> {
        let mut types = Vec::new();
        for item in self.items().added() {
            if item.krate() == self.krate()
                && !self.is_unstated(item.id())
                && let Some(closed) = self.closed().find(item.id())
                && let KindRef::Type(ty) = &closed.kind()
                && self.parametric_name(*ty).is_some()
            {
                types.push(*ty);
            }
        }
        types
    }

    /// The author's answer.
    pub fn parametric_proof(&self, ty: DataRef<'_>) -> Option<Term> {
        let name = self.parametric_name(ty)?;
        if self.in_invariants.contains(&name) {
            Some(Library::Needs.cite(self.krate(), &name))
        } else {
            None
        }
    }
}

/// `(D) (T ..) (ends) (T-read ..) (N ..) (model) → .. ↔ ..`
pub fn parametric_goal(ty: DataRef<'_>, has_model: bool) -> Term {
    let parameters = ty.item().generics().parameters();
    let named = statements::type_parameters(ty);
    let (mut binders, mut types) = (
        Named::new().with("declarations", logic("Declarations")),
        Vec::new(),
    );
    for (name, _) in &named {
        types.push((name.as_str(), binders.len()));
        binders.push(name.as_str(), Term::Universe(0));
    }

    binders.push("ends", logic("Ends"));
    for &(name, variable) in &types {
        binders.push(
            &format!("{name}-read"),
            logic("Reader").apply(Term::Local(variable)),
        );
    }
    for parameter in parameters {
        if let Parameter::Const(name) = parameter {
            binders.push(name.as_str(), logic("ℕ"));
        }
    }

    let model = binders.len();
    let agree = quote::cite("std", "Logic", "◌↔◌")
        .apply(holds(ty, has_model, types.len(), model, true))
        .apply(holds(ty, has_model, types.len(), model, false));
    binders.with("model", logic("CodeValue")).into_pis(agree)
}

/// It proves that goal if both sides compute to the same claim.
pub fn parametric_by_computing(ty: DataRef<'_>) -> Term {
    let same = || Term::lambda("holds", Term::Innermost(0));
    let mut proof = Term::lambda("model", Term::pair(same(), same()));
    for _ in 0..statements::type_parameters(ty).len() {
        proof = Term::lambda("_", Term::lambda("_", proof));
    }
    for parameter in ty.item().generics().parameters() {
        if matches!(parameter, Parameter::Const(_)) {
            proof = Term::lambda("_", proof);
        }
    }
    Term::lambda("declarations", Term::lambda("_", proof))
}

/// The invariant under the goal's binders, of the parameters' models or else of their values.
fn holds(
    ty: DataRef<'_>,
    has_model: bool,
    type_count: usize,
    model: usize,
    of_models: bool,
) -> Term {
    let part = |name: &str| statements::Library::Contracts.cite(ty.item(), name);
    let pick = |name: &str, variable: usize| {
        if of_models {
            logic(name)
        } else {
            Term::Local(variable)
        }
    };

    let mut reading = vec![Term::Local(0)];
    for _ in 0..type_count {
        reading.push(pick("CodeValue", reading.len()));
    }
    reading.push(Term::Local(reading.len()));
    for _ in 0..type_count {
        reading.push(pick("read_code", reading.len()));
    }
    let (mut next_type, mut next_constant) = (1usize, reading.len());

    if has_model || ty.get().is_enum() || statements::is_recursive(ty) {
        for constant in next_constant..model {
            reading.push(Term::Local(constant));
        }
        return apply_all(part("holds"), reading).apply(Term::Local(model));
    }
    reading.push(Term::Local(model));

    let mut claim = part("invariant");
    for parameter in ty.item().generics().parameters() {
        match parameter {
            Parameter::Type(_) => {
                claim = claim.apply(pick("CodeValue", next_type));
                next_type = next_type.saturating_add(1);
            }
            Parameter::Const(_) => {
                claim = claim.apply(Term::Local(next_constant));
                next_constant = next_constant.saturating_add(1);
            }
            Parameter::Witness(_) => {}
        }
    }
    while next_type <= type_count {
        claim = claim.apply(pick("CodeValue", next_type));
        next_type = next_type.saturating_add(1);
    }
    claim.apply(apply_all(part("read"), reading))
}
