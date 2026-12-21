// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs that a callee does only what the function's allowance and bounds do, apart from panics.

use super::defaults::{Kept, Next, Walk, as_any, by_cases};
use super::lemmas::{Guarantee, Lemmas};
use crate::Role;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::certificate::rows::MOST_SHARED;
use crate::ownership::facts::shared::replaced;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Exprs, Node};
use crate::terms::instances::Type;
use crate::walks::Visit;
use statements::{
    Summary, allowance_of, allowance_text, does_nothing, has_traits_spec, is_allowed_more,
    is_generic_method, logic, may_call, only_call, quote_allowance,
};

/// A node waits with its `cause`, which says that it does the operation.
#[derive(Clone, Copy)]
enum Doing<'a> {
    /// By one of its methods.
    Witness,
    /// By what its bound's member says, or by one of its own witnesses.
    GenericMethod(Expr<'a>),
    /// By its allowance, or by one of its witnesses.
    Function(Expr<'a>),
}

impl<'a> Builder<'a> {
    pub(crate) fn has_allowance(&self) -> bool {
        allowance_of(self.own.summary()).restricts()
    }

    /// Proves `DoesNoMore`. It asks `-effects` if the callee, or a method that it is given, may do more.
    pub(crate) fn by_allowance(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
        passes_panic: Expr<'a>,
    ) -> Expr<'a> {
        let (x, kept) = (self.exprs, self.keeps_allowance(called, decoded));
        let others = match kept {
            Some(proof) => for_other_operations(x, proof),
            None => {
                let effects = self.clause(called.function, "allows", &called.arguments, values);
                let sides = [effects, self.own_clause("allows", None)];
                let claim = Typed::apply(x, x.library("DoesNoOther"), &sides);
                self.ask(&format!("{name}-effects"), claim)
            }
        };
        let proof = x.call("by_both_parts", &[x.refl(), passes_panic, others]);
        match kept.and_then(|_| self.shared_allowed(called, decoded, proof)) {
            Some(shared) => shared,
            None => proof,
        }
    }

    /// If the function has no bounds and never panics, then its allowance is all that such a proof reads of it.
    fn shared_allowed(
        &mut self,
        called: &Called<'a>,
        decoded: &[Expr<'a>],
        proof: Expr<'a>,
    ) -> Option<Expr<'a>> {
        let (x, own) = (self.exprs, self.own.summary());
        let types = std::mem::take(&mut self.calling.passed_types);
        if !self.can_share_laws()
            || !panics_only_by_bounds(own)
            || self.does_io()
            || self.is_inherited()
            || types.len() != decoded.len()
            || called.function.signature().is_async()
            || self.behind_path(called, decoded).is_some()
            || x.has_more_nodes(proof, MOST_SHARED)
        {
            return None;
        }
        let itself = self.itself();
        if !self.witnesses_of(&itself)?.is_empty() {
            return None;
        }

        let limit = self.never_panicking(own);
        if self.does_only_allowance(called, proof) {
            let claim = x.call(
                "DoesNoMore",
                &[self.never_panicking(called.function.summary()), limit],
            );
            return self.share_by_hash("allowed", Role::Lemma, claim, self.by_allowance_alone());
        }

        let call = x.common("call");
        let mut binders = vec![(call, x.library("ThisCall"), self.state.this_call.decoded)];
        let mut values = Vec::new();
        for (position, (value, ty)) in decoded.iter().zip(types).enumerate() {
            let binder = x.common(&format!("passed-{position}"));
            let named = match binders.iter().find(|it| it.2 == *value) {
                Some(earlier) => x.bound(earlier.0),
                None if matches!(x.node(*value), Node::Apply(..) | Node::Project(..)) => {
                    binders.push((binder, ty, *value));
                    x.bound(binder)
                }
                None => *value,
            };
            values.push(Typed::fixed(named));
        }
        let effects = self.clause(called.function, "allows", &called.arguments, &values);
        let effects = replaced(
            x,
            effects.term,
            &[(self.guaranteed_call().term, x.bound(call))],
        );
        let named: Vec<(Expr<'a>, Expr<'a>)> = binders
            .iter()
            .map(|it| (it.2, x.bound(it.0)))
            .collect();
        let (mut claim, mut body) = (
            x.call("DoesNoMore", &[effects, limit]),
            replaced(x, proof, &named),
        );
        for &(binder, ty, _) in binders.iter().rev() {
            claim = x.pi(binder, ty, claim);
            body = x.lambda(binder, body);
        }
        let lemma = self.share_by_hash("allowed", Role::Lemma, claim, body)?;
        let arguments: Vec<Expr<'a>> = binders.iter().map(|it| it.2).collect();
        Some(x.apply(lemma, &arguments))
    }

    /// What one with no bounds does.
    fn never_panicking(&self, function: &Summary) -> Expr<'a> {
        let (x, allowance) = (self.exprs, quote_allowance(allowance_text(function)));
        let never = x.library("Never");
        let parts = [self.import(&allowance, &[]), x.constantly(never), never];
        self.logic("RattleDescriptions.Mode", "keeping_to", &parts)
    }

    fn does_only_allowance(&self, called: &Called<'a>, proof: Expr<'a>) -> bool {
        let x = self.exprs;
        let walked = x.given("any-call", self.decoded_call(), within_allowance(x));
        panics_only_by_bounds(called.function.summary())
            && x.spine(proof).1.last() == Some(&for_other_operations(x, walked))
    }

    fn by_allowance_alone(&self) -> Expr<'a> {
        let (x, cause) = (self.exprs, self.exprs.the("cause"));
        let others = for_other_operations(x, within_allowance(x));
        let never = x.function(&["cause"], x.call("from_never", &[cause]));
        x.call("by_both_parts", &[x.refl(), never, others])
    }

    /// What the function may do, if its bounds may do this.
    pub(super) fn allowed_with(&self, bounds: Expr<'a>) -> Expr<'a> {
        let allowance = quote_allowance(allowance_text(self.own.summary()));
        let keeping = self.import(&logic("keeping_to").apply(allowance), &[]);
        self.exprs
            .apply(keeping, &[bounds, self.import(&logic("Trivial"), &[])])
    }

    fn keeps_allowance(&mut self, called: &Called<'a>, values: &[Expr<'a>]) -> Option<Expr<'a>> {
        let x = self.exprs;
        let mut walk = Walk::new(Guarantee::KeepsAllowance, self.decoded_call());
        let mut visit = self.callee_does(&mut walk, called, values, x.the("cause"))?;
        loop {
            visit = match visit {
                Visit::Enter(Kept::Witness(witness)) => self.witness_does(&mut walk, &witness)?,
                Visit::Enter(Kept::Method(method)) => {
                    walk.lemmas.note_method();
                    let (mut cause, mut arguments) = (x.the("cause"), Vec::new());
                    for _ in 0..self.counted_arity(&method) {
                        arguments.push(x.field(cause, "0"));
                        cause = x.field(cause, "1");
                    }
                    if self.has_traits_spec(&method) {
                        walk.fold.value(x.call("from_never", &[cause]))
                    } else {
                        self.callee_does(&mut walk, &method, &arguments, cause)?
                    }
                }
                Visit::Leave(doing, cases) => {
                    let proof = doing.by(x, &mut walk.lemmas, &cases);
                    walk.fold.value(proof)
                }
                Visit::Done(proof) => return Some(self.with_lemmas(&walk.lemmas, proof)),
            };
        }
    }

    fn witness_does(
        &mut self,
        walk: &mut Walk<'a, Doing<'a>>,
        witness: &Type<'a>,
    ) -> Option<Next<'a, Doing<'a>>> {
        if self.is_assumed(witness) {
            let own = self.by_own_bound(&mut walk.lemmas, witness, self.exprs.the("cause"))?;
            return Some(walk.fold.value(own));
        }
        if let Some(cited) = self.cite_lemma(&mut walk.lemmas, witness) {
            return Some(walk.fold.value(cited));
        }
        walk.lemmas.begin(witness);
        Some(walk.fold.after(self.methods_kept(witness)?, Doing::Witness))
    }

    /// `MayDo` lists nothing for such a method, as each call of it answers to the spec.
    fn has_traits_spec(&self, method: &Called<'a>) -> bool {
        let declared = method.function.declared;
        !is_generic_method(declared)
            && matches!(has_traits_spec(self.plan.summaries(), declared), Ok(true))
    }

    fn callee_does(
        &mut self,
        walk: &mut Walk<'a, Doing<'a>>,
        called: &Called<'a>,
        values: &[Expr<'a>],
        cause: Expr<'a>,
    ) -> Option<Next<'a, Doing<'a>>> {
        match &self.behind_path(called, values) {
            Some((inner, fields)) => self.function_does(walk, inner, fields, cause),
            None => self.function_does(walk, called, values, cause),
        }
    }

    fn function_does(
        &mut self,
        walk: &mut Walk<'a, Doing<'a>>,
        called: &Called<'a>,
        values: &[Expr<'a>],
        cause: Expr<'a>,
    ) -> Option<Next<'a, Doing<'a>>> {
        let (x, summary) = (self.exprs, called.function.summary());
        if let Some((witness, _)) = &called.bound {
            if summary.has_guarantees {
                return None;
            }
            if called.has_own_arguments() {
                let kept = self.generic_kept(called, witness)?;
                let lemma = self.cite_at(called.function, "does_with_own", &called.arguments);
                let split = x.apply(
                    self.import(&statements::logic("at_this_operation"), &[]),
                    &[lemma, x.field(x.the("is_other"), "no_panic"), cause],
                );
                return Some(walk.fold.after(kept, Doing::GenericMethod(split)));
            }
            let position = self.position_of_method(witness, called.function)?;
            let by_method = as_any(x, x.nested(values, cause), position);
            let own = self.by_own_bound(&mut walk.lemmas, witness, by_method)?;
            return Some(walk.fold.value(own));
        }
        if called.function.is_empty_drop() {
            return Some(walk.fold.value(x.call("from_never", &[cause])));
        }
        if does_nothing(summary) {
            return Some(walk.fold.value(x.call("from_no_effects", &[cause])));
        }
        if let Some((name, is_on_a_number)) = only_call(summary)
            && may_call(self.own.summary(), name)
        {
            let rule = if is_on_a_number {
                "by_call_on"
            } else {
                "by_call_named"
            };
            return Some(
                walk.fold
                    .value(x.call(rule, &[x.field(cause, "0"), x.refl()])),
            );
        }
        if !is_allowed_more(self.own.summary(), summary) {
            return None;
        }
        let cause = if summary.has_limit {
            x.field(cause, "1")
        } else {
            cause
        };
        Some(
            walk.fold
                .after(self.witnesses_kept(called)?, Doing::Function(cause)),
        )
    }

    /// The allowance comes first, and then the bounds.
    fn by_own_bound(
        &mut self,
        lemmas: &mut Lemmas<'a>,
        witness: &Type<'a>,
        cause: Expr<'a>,
    ) -> Option<Expr<'a>> {
        lemmas.note_own_bound();
        let own = self.itself();
        for (position, other) in self.witnesses_of(&own)?.iter().enumerate() {
            if self.is_same_type(witness, other) {
                return Some(as_any(self.exprs, cause, position.saturating_add(1)));
            }
        }
        None
    }
}

fn within_allowance<'a>(x: &'a Exprs) -> Expr<'a> {
    let cause = x.the("cause");
    by_allowance_or(x, cause, by_cases(x, cause, &[]))
}

fn panics_only_by_bounds(it: &Summary) -> bool {
    it.never_panics && it.is_plain && !it.has_guarantees && !it.keeps_defaults && !it.has_limit
}

impl<'a> Doing<'a> {
    fn by(self, x: &'a Exprs, lemmas: &mut Lemmas<'a>, cases: &[Expr<'a>]) -> Expr<'a> {
        match self {
            Doing::Witness => lemmas.end(x, by_cases(x, x.the("cause"), cases)),
            Doing::GenericMethod(cause) => by_cases(x, cause, cases),
            Doing::Function(cause) => by_allowance_or(x, cause, by_cases(x, x.the("cause"), cases)),
        }
    }
}

/// Proves `DoesNoOther`, from a proof that an allowance or a bound covers what `cause` does.
pub(super) fn for_other_operations<'a>(x: &'a Exprs, proof: Expr<'a>) -> Expr<'a> {
    x.function(
        &["operation", "is_other", "cause"],
        x.call("is_kept_to", &[x.the("is_other"), proof]),
    )
}

/// `does` is by an allowance that fits in the function's, or else by a bound. That case has its own `cause`.
pub(super) fn by_allowance_or<'a>(x: &'a Exprs, does: Expr<'a>, by_bounds: Expr<'a>) -> Expr<'a> {
    x.call(
        "by_allowance_or",
        &[
            x.the("is_other"),
            does,
            x.refl(),
            x.function(&["cause"], by_bounds),
        ],
    )
}
