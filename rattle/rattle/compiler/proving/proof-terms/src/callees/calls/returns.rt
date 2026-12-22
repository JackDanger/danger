// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Returns and panics.

use super::named;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::ghosts::is_of_closure;
use crate::handles::Operand;
use crate::handles::steps::Step;
use crate::items::Callable;
use base::ItemPath;

impl<'a> Builder<'a> {
    pub(crate) fn is_derived(&self, name: &str) -> bool {
        let implementation = self.own.signature().implementation();
        (matches!(implementation, types::Implementation::Derived) || is_of_closure(&self.own_scope))
            && self.own.seen.item().name() == name
            && !self.is_inherited()
    }

    /// A derived drop has its trait's clause, but it usually computes to `⊤`.
    fn promises_something(&self) -> bool {
        self.own.clauses().has_ensures
            && (!self.is_derived("drop") || self.shows_its_fields())
            && !self.keeps_empty_default()
            && !self.closure_lacks(self.own, "ensures")
    }

    /// Whether it is a closure's method, and the closure has no such clause, nor an inferred `requires`.
    pub(crate) fn closure_lacks(&self, callee: Callable<'a>, keyword: &str) -> bool {
        matches!(&self.scope_of(callee), Ok(terms) if is_of_closure(terms))
            && !self.is_hidden_method(callee)
            && !callee
                .summary()
                .wordings
                .iter()
                .any(|it| it.part.as_str() == keyword)
            && !(keyword == "requires" && self.has_inferred_goals(callee))
    }

    pub(crate) fn give_back(
        &mut self,
        operand: Operand<'a>,
        step: &Step<'a>,
    ) -> Result<(), Unsupported> {
        if self.is_async() {
            return self.return_ready(operand, self.name_of(step)?);
        }

        let is_of_result = if let Some((_, on_return)) = self.resources.hands.own_rests {
            Some(self.leave_starred(operand, self.name_of(step)?, on_return)?)
        } else {
            None
        };
        let (argument, value) = self.argument(operand)?;
        let claim = self.own_clause("ensures", Some(value.typed));
        let ensured = if let Some(io) = self.state.io {
            self.io_ensured(io, self.name_of(step)?, value.typed)
        } else if let Some(is_paid) = self.own_debt_is_paid() {
            self.exprs.lifted(self.ask(self.name_of(step)?, is_paid))
        } else if let Some(proof) = self.ensure_by_return(value.typed.term) {
            claim.backward(self.exprs, self.exprs.convert(claim.term, proof, true))
        } else if let Some(goal) = step.name()
            && let Some(proof) = self.ensure_with_kept(goal, value.typed.term)
        {
            claim.backward(self.exprs, self.exprs.convert(claim.term, proof, true))
        } else if let Some(fact) = self.ensured_by_default() {
            claim.backward(
                self.exprs,
                self.as_passed(claim.term).backward(self.exprs, fact),
            )
        } else if let Some(proof) = self.is_a_clone(value.typed.term).or(self.is_a_default()) {
            claim.backward(self.exprs, self.exprs.convert(claim.term, proof, true))
        } else if let Some(proof) = self.is_shown(value.typed.term) {
            claim.backward(self.exprs, self.exprs.convert(claim.term, proof, true))
        } else if let Some(proof) = self.fields_are_dropped() {
            claim.backward(self.exprs, self.exprs.convert(claim.term, proof, true))
        } else if let Some(proof) = self.fields_drop_nothing() {
            claim.backward(self.exprs, self.exprs.convert(claim.term, proof, true))
        } else if self.is_derived("clone_in_bulk") || self.is_derived("fill_in_bulk") {
            let x = self.exprs;
            let tests = ItemPath::root("RattleChecker")
                .child("Proofs")
                .child("Tests");
            let proof = x.apply(x.global(&tests, "never_both"), &[x.refl()]);
            claim.backward(self.exprs, self.exprs.convert(claim.term, proof, true))
        } else if self.value_of_constant(self.own).is_some() {
            claim.backward(
                self.exprs,
                self.exprs.convert(claim.term, self.exprs.refl(), true),
            )
        } else if let Some(fact) = self.as_derived(value.typed.term) {
            self.ask_answered(self.name_of(step)?, claim, fact)
        } else if let Some(proof) = self.ensured_by_any_hasher() {
            self.ask_answered(self.name_of(step)?, claim, proof)
        } else if let Some(proof) = self.ensured_by_any_future() {
            self.exprs.convert(claim.term, proof, true)
        } else if let Some(proof) = self.ensured_by_empty_members() {
            self.exprs.convert(claim.term, proof, true)
        } else if self.promises_something() {
            let mut clauses = Vec::new();
            for field in named(&self.written_function().summary().ensures_fields) {
                clauses.push((
                    field.as_str(),
                    self.own_clause(&format!("ensures-{}", field.as_str()), Some(value.typed)),
                ));
            }
            self.ask_each(self.name_of(step)?, claim, &clauses)
        } else {
            self.exprs.convert(claim.term, self.exprs.unit(), true)
        };

        self.last_step("return", &[argument]);
        let proof = if let Some(it) = is_of_result {
            self.exprs.pair(it, ensured)
        } else {
            self.with_debts_paid(ensured)
        };
        self.conclude(proof);
        Ok(())
    }
}
