// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound on a type that is `OnAccount`. Each of its methods may have a triple on the thread's account.

use super::Generics;
use super::picked::is_generic_method;
use crate::terms::variable;
use crate::values::Value;
use antt::Term;
use types::{KindRef, TraitRef};

impl<'a> Generics<'a> {
    pub(super) fn has_rules(&self, subject: &Value<'a>) -> bool {
        matches!(self.item.kind(), KindRef::Function(_)) && subject.is_among(&self.on_account)
    }
}

/// The variable that gives each method's rule by its index.
pub fn rules_of(bound: &str) -> String {
    format!("{bound}-rules")
}

/// Binds that variable, and a name for each rule, such as `F-FnOnce-call_once-rule`.
pub(super) fn taking_rules(bound: &str, of: TraitRef<'_>, mut body: Term) -> Term {
    let rules = rules_of(bound);
    for (index, method) in of.methods().iter().enumerate() {
        if !is_generic_method(method.item()) {
            body = Term::let_in(
                &format!("{bound}-{}-rule", method.item().name()),
                variable(&rules).apply(Term::Number(index as u64)),
                body,
            );
        }
    }
    Term::lambda(&rules, body)
}
