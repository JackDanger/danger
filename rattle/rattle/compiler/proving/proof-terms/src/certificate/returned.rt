// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function whose proof knows what its future hides, and a method that only passes its call on.

use crate::builder::Builder;
use crate::callees::recursion::replaced;
use crate::ownership::values::Typed;
use crate::terms::expr::{Braces, Expr, Exprs, Node};
use crate::terms::rewrite::Rewrite;

impl<'a> Builder<'a> {
    /// A definition's type or body, with a future's outline as the instance of `X-Hidden`.
    pub(crate) fn at_pick(&self, term: Expr<'a>) -> Expr<'a> {
        match self.outline_for(term) {
            Some(outline) => with_instance(self.exprs, outline, term),
            None => term,
        }
    }

    /// Whether it is a method of a closure that is a function's path.
    pub(crate) fn is_forwarder(&self) -> bool {
        self.referent_of(self.own).is_some()
    }

    /// A forwarder ends when its callee does, and may do what its callee may.
    pub(crate) fn same_guarantee(&self, claim: Expr<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        if let Some((callee, own)) = x.split(claim, "DoesNoMore")
            && self.is_forwarder()
        {
            let operation = [x.the("operation")];
            let done = self
                .as_passed(x.apply(callee, &operation))
                .forward(x, x.the("does"));
            let allowed = self.as_passed(x.apply(own, &operation)).backward(x, done);
            return Some(x.call("as_typed", &[claim, self.for_each_operation(allowed)]));
        }

        let (premise, conclusion) = x.split(claim, "Entails")?;
        if !self.is_forwarder() {
            return None;
        }
        let of_callee = self.as_passed(premise).forward(x, x.the("holds"));
        let proof = x.function(
            &["holds"],
            self.as_passed(conclusion).backward(x, of_callee),
        );
        Some(x.call("entailment", &[premise, conclusion, proof]))
    }

    /// A callee's `requires`, where that is the function's own.
    pub(crate) fn same_requirement(&self, claim: Typed<'a>) -> Expr<'a> {
        let (x, required) = (self.exprs, self.exprs.the("required"));
        if !self.is_forwarder() {
            return required;
        }
        let own = self.own_clause("requires", None);
        claim.backward(
            x,
            self.as_passed(own.term)
                .forward(x, own.forward(x, required)),
        )
    }

    /// Its path takes a claim about the function's arguments to one about those that it passes on. Each
    /// `&mut Self` is known to end as the borrow of its field does.
    pub(crate) fn as_passed(&self, claim: Expr<'a>) -> Typed<'a> {
        let (x, mut moving) = (self.exprs, Vec::new());
        for entry in self.state.entries() {
            if let [only] = self.asked.parts.of(entry)
                && x.text(entry.binder.name).starts_with("end-")
                && let Node::Apply(equation, _) = x.node(only.ty)
                && let Node::Apply(_, last) = x.node(equation)
                && let Node::Project(reference, _) = x.node(last)
            {
                let typed = x.call(
                    "entailment",
                    &[only.ty, only.ty, x.function(&["it"], x.the("it"))],
                );
                let new = x.on(x.apply(typed, &[x.known(entry, None)]));
                moving.push((
                    reference,
                    x.value(&[("old", x.field(reference, "old")), ("new", new)]),
                ));
            }
        }
        Typed {
            term: claim,
            path: replaced(x, claim, &moving),
        }
    }
}

/// A declared record can't be inside a `let`, so the `let` goes in each of its parts.
fn with_instance<'a>(x: &'a Exprs, instance: Expr<'a>, term: Expr<'a>) -> Expr<'a> {
    let mut rewrite = Rewrite::of(x, term);
    while let Some(part) = rewrite.next() {
        match x.node(part) {
            Node::Lambda(..) | Node::Pi(..) | Node::Record(Braces::Declared, _) => rewrite.enter(),
            Node::InstancePi(..) => rewrite.enter_last(),
            Node::Opened(_)
            | Node::Universe(_)
            | Node::UniverseAboveLevel(_)
            | Node::UniverseOfBody
            | Node::OwnUniverse
            | Node::UniverseAboveBothLevels => rewrite.put(part),
            _ => rewrite.put(x.add(Node::LetInstance(instance, part))),
        }
    }
    rewrite.result()
}
