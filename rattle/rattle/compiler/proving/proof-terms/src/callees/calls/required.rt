// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of a callee's `requires` is a goal, unless it asks only for preconditions that its closures lack.
//!
//! Such a clause is like `F-FnOnce.pre work tt`, or is made of those by `×` and `(it : T) →`.

use super::named;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::certificate::wordings::term_of;
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use antt::{Form, Part};
use statements::{Arguments, Error, Slot, Sort, Summary, Terms, Value};

impl<'a> Builder<'a> {
    pub(super) fn ask_requires(
        &mut self,
        called: &Called<'a>,
        goal: &str,
        whole: Typed<'a>,
        values: &[Typed<'a>],
    ) -> Expr<'a> {
        if let Some(proof) = self.ask_of_closure(called, goal, whole, values) {
            return proof;
        }

        let mut clauses = Vec::new();
        for field in named(&called.function.summary().requires_fields) {
            let part = format!("requires-{}", field.as_str());
            let claim = self.clause(called.function, &part, &called.arguments, values);
            let goal = format!("{goal}-clause-{}", field.as_str());
            clauses.push((
                field.as_str(),
                self.ask_required(called, &part, &goal, claim),
            ));
        }

        if clauses.is_empty() {
            return self.ask_required(called, "requires", goal, whole);
        }
        self.exprs
            .convert(whole.term, self.exprs.value(&clauses), true)
    }

    fn ask_required(
        &mut self,
        called: &Called<'a>,
        part: &str,
        goal: &str,
        claim: Typed<'a>,
    ) -> Expr<'a> {
        // Such a method's summary has the wordings of the function that returns its type.
        if self.is_hidden_method(called.function) {
            return self.ask(goal, claim);
        }
        if let Some(clause) = term_of(called.function.summary(), part)
            && let Some(proof) = self.lacks_preconditions(called, clause)
        {
            return self.exprs.convert(claim.term, proof, true);
        }
        if let Some(proof) = self.ask_by_fields(called, part, goal, claim) {
            return proof;
        }
        self.ask(goal, claim)
    }

    /// For a clause that is some binders and then its only `pre`, if that is inferred.
    fn ask_by_fields(
        &mut self,
        called: &Called<'a>,
        part: &str,
        goal: &str,
        claim: Typed<'a>,
    ) -> Option<Expr<'a>> {
        let summary = called.function.summary();
        let (mut last, mut binder_count) = (term_of(summary, part)?, 0usize);
        while let Form::Pi(conclusion) = last.form() {
            (last, binder_count) = (conclusion, binder_count.saturating_add(1));
        }

        let witness = self.witness_of_pre(called, last)?;
        if may_assume_pre(summary, part) {
            return None;
        }
        self.ask_of_passed(&witness, binder_count, goal, claim)
    }

    fn lacks_preconditions(&mut self, called: &Called<'a>, clause: Part<'_>) -> Option<Expr<'a>> {
        let (x, mut claims, mut proofs) = (self.exprs, with_parts(clause), Vec::new());
        while let Some(claim) = claims.pop() {
            let proof = match claim.form() {
                Form::Pi(_) => x.constantly(proofs.pop()?),
                Form::Product(..) => x.pair(proofs.pop()?, proofs.pop()?),
                _ => self.lacks_precondition(called, claim)?,
            };
            proofs.push(proof);
        }
        proofs.pop()
    }

    fn lacks_precondition(&mut self, called: &Called<'a>, claim: Part<'_>) -> Option<Expr<'a>> {
        let witness = self.witness_of_pre(called, claim)?;
        self.always_allowed(&witness).ok()
    }

    /// For a claim like `F-FnOnce.pre work tt`, what the call passes for that bound.
    fn witness_of_pre(&mut self, called: &Called<'a>, claim: Part<'_>) -> Option<Type<'a>> {
        let Some((name, 2)) = claim.head() else {
            return None;
        };
        let members = name.strip_suffix(".pre")?;

        let (mut terms, other) = (
            self.scope_of(called.function).ok()?,
            self.scope_of(called.function).ok()?,
        );
        let own = other.scope.own();
        for slot in other.scope.slots() {
            if slot.name.as_str() == members
                && let Some(bound) = bound_with_members(&mut terms, slot, &own)
            {
                let bound = self.stated(bound).ok()?;
                let witness = self.at_arguments(&mut terms, &bound, called);

                // The call's lifetimes aren't in scope here.
                return Some(self.at_static(&witness));
            }
        }
        None
    }
}

/// A parse leaves out the binders' types, so this goes by whether the clause names a second `pre`.
fn may_assume_pre(summary: &Summary, part: &str) -> bool {
    for wording in &summary.wordings {
        if wording.part.as_str() == part
            && let Some((_, rest)) = wording.text.as_str().split_once(".pre")
        {
            return rest.contains(".pre");
        }
    }
    true
}

/// The bound whose members are in the slot.
fn bound_with_members<'a>(
    terms: &mut Terms<'a>,
    slot: &Slot,
    own: &Arguments<'a>,
) -> Option<Result<Value<'a>, Error>> {
    match slot.sort {
        Sort::Members => Some(terms.scope.follow(&slot.path, own)),
        _ => None,
    }
}

/// The clause, and each claim in it that is a factor or a conclusion, in the order that they are written.
fn with_parts<'s>(clause: Part<'s>) -> Vec<Part<'s>> {
    let (mut all, mut pending) = (Vec::new(), vec![clause]);
    while let Some(claim) = pending.pop() {
        all.push(claim);
        match claim.form() {
            Form::Pi(conclusion) => pending.push(conclusion),
            Form::Product(first, second) => {
                pending.push(second);
                pending.push(first);
            }
            _ => {}
        }
    }
    all
}
