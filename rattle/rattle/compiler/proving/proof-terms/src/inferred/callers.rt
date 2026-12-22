// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whoever calls such a closure, or passes it on, is asked each field of its `pre` as a goal of its own.

use super::Contract;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::recursion::replaced;
use crate::items::Callable;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Node};
use crate::terms::instances::Type;
use statements::Inferred;
use types::{DataRef, HeadRef, KindRef, OwnerRef};

fn closure_of<'a>(method: types::FunctionRef<'a>) -> Option<DataRef<'a>> {
    match method.owner() {
        OwnerRef::Impl(owner) if let HeadRef::Named(it) = owner.self_ty().head_ref() => Some(it),
        _ => None,
    }
}

impl<'a> Builder<'a> {
    fn inferred_contract(&self, method: base::ItemId) -> Option<&'a Contract> {
        let written = self.written?;
        if let Some(unread) = written.unread {
            unread.note_use(self.own.id());
            unread.note_use(method);
        }
        written.closures.seen_by(self.own.id(), method)
    }

    /// Whether it is a closure's method whose inferred `pre` may have a field.
    pub(crate) fn has_inferred_goals(&self, method: Callable<'a>) -> bool {
        match self.inferred_contract(method.id()) {
            Some(contract) => !contract.goals.is_empty(),
            None => matches!(
                statements::inferred_of(self.plan.summaries(), method.item()),
                Some(Inferred::PreAndPost)
            ),
        }
    }

    /// Whether it is a closure's method for a weaker trait than the closure's own.
    pub(super) fn forwards_to_body(&self) -> bool {
        self.asked.reading.is_some()
            && matches!(closure_of(self.own.declared), Some(it) if it.get().body() != Some(self.own.id()))
    }

    /// The inferred contracts of the closures that the function uses, to show above its goals.
    pub(crate) fn closures_text(&self) -> String {
        let mut text = String::new();
        if self.asked.goals.is_empty() {
            return text;
        }
        for item in self.source.closures() {
            if let Some(contract) = self.inferred_contract(item.id())
                && self.uses_closure_of(item.id())
            {
                text.push_str(&contract.text);
            }
        }

        if !text.is_empty() {
            text.push_str(&format!("-- the goals of `{}`:\n", self.name));
        }
        text
    }

    fn uses_closure_of(&self, method: base::ItemId) -> bool {
        if let Some(item) = self.plan.closed().find(method)
            && let KindRef::Function(function) = item.kind()
            && let Some(closure) = closure_of(function)
        {
            let id = closure.id();
            return self.planned.uses().iter().any(|it| it.id() == id);
        }
        false
    }

    /// A proof of a call's `requires`, if it calls such a closure.
    pub(crate) fn ask_of_closure(
        &mut self,
        called: &Called<'a>,
        goal: &str,
        whole: Typed<'a>,
        values: &[Typed<'a>],
    ) -> Option<Expr<'a>> {
        let (x, contract) = (self.exprs, self.inferred_contract(called.function.id())?);
        let (&[receiver, arguments], false) = (values, contract.goals.is_empty()) else {
            return None;
        };
        let closure = match called.function.item().name() {
            "call" => x.field(receiver.term, "now"),
            "call_mut" => x.field(receiver.term, "old"),
            _ => receiver.term,
        };

        let mut fields = Vec::new();
        for name in &contract.goals {
            let field = self.cite_at(called.function, &format!("pre-{name}"), &called.arguments);
            let claim = Typed::fixed(x.apply(field, &[closure, arguments.term]));
            let asked = if self.forwards_to_body() {
                name.clone()
            } else {
                format!("{goal}-{name}")
            };
            fields.push((name.as_str(), self.ask(&asked, claim)));
        }
        let proof = x.lifted(x.value(&fields));
        Some(whole.backward(x, x.convert(whole.term, proof, true)))
    }

    /// A proof of a clause that ends in the `pre` of this witness, after so many binders, if that is such a
    /// closure's. Each goal is the clause with one field in place of the `pre`.
    pub(crate) fn ask_of_passed(
        &mut self,
        witness: &Type<'a>,
        binder_count: usize,
        goal: &str,
        whole: Typed<'a>,
    ) -> Option<Expr<'a>> {
        let (x, mut binders, mut fields) = (self.exprs, Vec::new(), Vec::new());
        for _ in 0..binder_count {
            binders.push(x.fresh("given"));
        }

        for (name, claim) in self.split_clause(witness, x.as_written(whole.term))? {
            let answer = self.ask(&format!("{goal}-{name}"), Typed::fixed(claim));
            let mut proof = x.call("as_typed", &[claim, answer]);
            for binder in &binders {
                proof = x.apply(proof, &[x.bound(*binder)]);
            }
            fields.push((name, x.lowered(proof)));
        }

        let mut proof = x.lifted(x.value(&fields));
        while let Some(binder) = binders.pop() {
            proof = x.lambda(binder, proof);
        }
        Some(whole.backward(x, x.convert(whole.term, proof, true)))
    }

    fn split_clause(
        &self,
        witness: &Type<'a>,
        clause: Expr<'a>,
    ) -> Option<Vec<(&'a str, Expr<'a>)>> {
        let HeadRef::Impl(owner) = witness.named else {
            return None;
        };
        let declared = *owner.methods().first()?;
        let contract = self.inferred_contract(declared.id())?;
        let method = self.callable_at(declared, &witness.decided_levels()).ok()?;
        let members = self.cite_beside(method, owner.item(), "members", &witness.parts);

        let mut claims = Vec::new();
        for name in &contract.goals {
            let field = self.cite_at(method, &format!("pre-{name}"), &witness.parts);
            let narrowed = self.with_pre(members, declared.item().name(), field);
            let claim = replaced(self.exprs, clause, &[(members, narrowed)]);
            if claim == clause {
                return None;
            }
            self.note_same_clause(clause, claim);
            claims.push((name.as_str(), claim));
        }
        if claims.is_empty() {
            None
        } else {
            Some(claims)
        }
    }

    fn with_pre(&self, members: Expr<'a>, method: &str, field: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let (closure, arguments) = (x.fresh("self"), x.fresh("arguments"));
        let pre = self.at_logic_level(x.apply(field, &[x.bound(closure), x.bound(arguments)]));

        let mut fields = vec![(x.common("pre"), x.lambda(closure, x.lambda(arguments, pre)))];
        let (ends, allows) = (format!("{method}-total_if"), format!("{method}-allows"));
        for other in ["post", ends.as_str(), allows.as_str(), "is-large"] {
            fields.push((x.common(other), x.field(members, other)));
        }
        x.record(crate::terms::expr::Braces::Value, &fields)
    }

    /// So that it is shown with the clause's text.
    fn note_same_clause(&self, mut clause: Expr<'a>, mut claim: Expr<'a>) {
        let x = self.exprs;
        while let (Node::Apply(original, _), Node::Apply(changed, _)) = (
            x.node(clause),
            x.node(claim),
        ) {
            if let Some((function, part)) = self.clause_at(original) {
                return self.note_clause(changed, function, &x.text(part));
            }
            (clause, claim) = (original, changed);
        }
    }
}
