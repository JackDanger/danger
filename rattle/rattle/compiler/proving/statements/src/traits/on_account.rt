// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `F: FnOnce(A) + OnAccount`, which adds `F-FnOnce-call_once-rule`, a triple on the thread's account.

use crate::callable::method_arguments;
use crate::names::{Named, logic, quote_bool};
use crate::scope::{Scope, Sort, Value};
use crate::terms::{Selection, Terms};
use crate::writing::{After, Draft, draft, value_type, value_types};
use crate::{Error, Flaw, Library, if_stated, is_generic_method};
use antt::Term;
use base::checked;
use types::{FunctionRef, LangItem};

impl<'a> Scope<'a> {
    pub(crate) fn add_rules(&mut self) -> Result<(), Error> {
        let marked = self.bounded_by(LangItem::OnAccount)?;
        if marked.is_empty() {
            return Ok(());
        }

        for slot in &self.slots_of(Sort::Members) {
            let witness = self.follow(&slot.path, &self.own())?;
            if !self.part(&witness, 0)?.is_among(&marked) {
                continue;
            }

            let (of, _) = self.bound_of(&witness)?;
            for (index, method) in of.methods().iter().enumerate() {
                if !is_generic_method(*method) {
                    let name = format!("{}-{}-rule", slot.name, method.item().name());
                    let path = longer(&slot.path, checked::to_u32(index));
                    self.add_slot(&name, Sort::Rule, &path)?;
                }
            }
        }
        Ok(())
    }

    /// The witness that a rule's path leads to, and its method's index.
    pub(crate) fn ruled(
        &mut self,
        path: &[u32],
        at: &crate::Arguments<'a>,
    ) -> Result<(Value<'a>, u32), Error>
        requires { 1 < length path.now }
    {
        let last = path.len() - 1;
        Ok((self.follow(&path[..last], at)?, path[last]))
    }
}

fn longer(path: &[u32], next: u32) -> Vec<u32>
    ensures { length result ≡ length path.now + 1 }
{
    let mut longer = path.to_vec();
    longer.push(next);
    longer
}

impl<'a> Terms<'a> {
    fn ruled_method(&mut self, witness: &Value<'a>, index: u32) -> Result<FunctionRef<'a>, Error> {
        let (of, _) = self.scope.bound_of(witness)?;
        let method = of.methods().get(index as usize).copied();
        method.ok_or(Error::IllFormed(Flaw::MissingSlot))
    }

    /// What a condition on a method's call binds. The last one goes on to the result and the new account.
    fn rule_binders(
        &mut self,
        witness: &Value<'a>,
        index: u32,
        is_last: bool,
    ) -> Result<Named, Error> {
        let method = self.ruled_method(witness, index)?;
        let at = method_arguments(method.item(), self.scope.bound_of(witness)?.1);
        let (output, parameters) = self.split_signature(method, &at)?;

        let mut binders = Named::new().with("_", logic("ThisCall"));
        for parameter in &parameters {
            binders.push("_", self.value_type(parameter)?);
        }
        if is_last {
            binders.push("_", self.value_type(&output)?);
            binders.push("_", logic("Account"));
        }
        Ok(binders)
    }

    pub(crate) fn type_of_rule(&mut self, witness: &Value<'a>, index: u32) -> Result<Term, Error> {
        let call = self.rule_binders(witness, index, false)?;
        let last = self.rule_binders(witness, index, true)?;
        let limit = self.rule_binders(witness, index, false)?;
        Ok(
            logic("BoundRule")
                .apply(call.into_pis(Term::UniverseAboveLevel(0)))
                .apply(limit.into_pis(logic("Effects")))
                .apply(last.into_pis(Term::UniverseAboveLevel(0))),
        )
    }

    /// The rule of a method of one of the item's own bounds.
    pub fn own_rule(&mut self, witness: &Value<'a>, index: u32) -> Result<Option<Term>, Error> {
        let own = self.scope.own();
        for slot in &self.scope.slots_of(Sort::Rule) {
            if let Some((bound, its)) = &if_stated(self.scope.ruled(&slot.path, &own))?
                && *its == index
                && bound.is(&witness.general())
            {
                return Ok(Some(self.variable(slot)));
            }
        }
        Ok(None)
    }

    /// What a caller passes for a method's rule. It then has to show the bound at that.
    pub fn rule_of(&mut self, witness: &Value<'a>, index: u32) -> Result<Term, Error> {
        let rule = self.draft_rule(witness, index)?;
        self.write(rule)
    }

    pub(crate) fn draft_rule(
        &mut self,
        witness: &Value<'a>,
        index: u32,
    ) -> Result<Draft<'a>, Error> {
        if let Some(rule) = self.own_rule(witness, index)? {
            return Ok(draft(rule));
        }

        let declared = self.ruled_method(witness, index)?;
        if let Some(it) = witness.as_impl() {
            for method in &it.methods() {
                if method.item().name() == declared.item().name()
                    && self.changing.contains(&method.id())
                {
                    let (item, plain) = (method.item(), Selection::Plain);
                    let at = method_arguments(item, witness.arguments());
                    let rule = self.draft_cite(Library::Contracts, item, "rule", &at, plain)?;
                    return Ok(draft(logic("given_rule")).apply(rule.apply(logic("no_ghosts"))));
                }
            }
        }

        // It doesn't name the types that it binds, but they have to have values.
        let at = method_arguments(declared.item(), self.scope.bound_of(witness)?.1);
        let (output, parameters) = self.split_signature(declared, &at)?;
        let types = draft(logic("ThisCall"))
            .apply_all(value_types(&parameters, None))
            .apply(value_type(&output));
        Ok(types.then(After::NoRule {
            parameters: parameters.len(),
        }))
    }
}

/// For a method with this many parameters.
pub(crate) fn no_rule(parameters: usize) -> Term {
    let of_call = |body: &str| {
        let mut term = Term::lambda("_", logic(body));
        for _ in 0..parameters {
            term = Term::lambda("_", term);
        }
        term
    };
    let at_the_end = Term::lambda("_", Term::lambda("_", of_call("Never")));
    Named::new()
        .with("is_given", quote_bool(false))
        .with("requires", Term::lambda("_", of_call("Never")))
        .with("ensures", Term::lambda("_", at_the_end))
        .with("total_if", Term::lambda("_", of_call("Never")))
        .with("allows", of_call("any_effects"))
        .into_record()
}
