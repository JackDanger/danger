// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds of a method that a new `dyn` promises will end.
//! `logic/checker/src/Generics/Stored.antt` has the rules.

use crate::builder::Builder;
use crate::callees::bounds::sharing::{are_identical_needs, is_identical};
use crate::callees::bounds::{Called, Need};
use crate::callees::pointer_methods::as_closure;
use crate::callees::recursion::Reached;
use crate::callees::relaxed::Span;
use crate::callees::showing::Goal;
use crate::items::Member;
use crate::terms::expr::{Binder, Expr};
use crate::terms::instances::Type;
use crate::walks::{Fold, Visit};

/// A method, and how long its bounds have to hold.
#[derive(Drop)]
struct Asked<'a>(Called<'a>, Span<'a>);

/// A need's proof. It may cite a proof of its method's bounds, which this rule binds.
#[derive(Clone, Copy)]
struct Step<'a> {
    proof: Expr<'a>,
    binds: Option<(Expr<'a>, Binder<'a>)>,
}

/// An impl's other methods cite the same proof, or else it would grow exponentially with a type's depth.
#[derive(Drop)]
struct Shared<'a> {
    witness: Type<'a>,
    needs: Vec<(Need<'a>, Span<'a>, u32)>,
    binder: Binder<'a>,
}

impl<'a> Builder<'a> {
    /// The checker's `Stored`, unless a bound is the function's own or has no rule.
    pub(super) fn stored_bounds(
        &mut self,
        called: &Called<'a>,
        span: Span<'a>,
    ) -> Option<Expr<'a>> {
        let mut fold: Fold<Asked<'a>, Vec<Step<'a>>, Expr<'a>> = Fold::new();
        let mut visit = Visit::Enter(Asked(called.clone(), span));
        loop {
            visit = match visit {
                Visit::Enter(asked) => {
                    let mut inner = Vec::new();
                    let steps = self.stored_steps(&asked, &mut inner)?;
                    fold.after(inner, steps)
                }
                Visit::Leave(steps, shown) => fold.value(self.all_stored(steps, shown)?),
                Visit::Done(proof) => return Some(proof),
            };
        }
    }

    /// Whether an impl's method has a lower rank, and has just the signature that a bound gives it.
    pub(super) fn can_be_stored(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        method: &Called<'a>,
    ) -> bool {
        if method.bound.is_some()
            || self.is_hidden_method(method.function)
            || self.takes_own_bound(method)
            || as_closure(witness).is_some()
            || !matches!(self.reach_of(method.function), Ok(Reached::Lower))
            || !matches!(&self.narrowing(method, member), Ok(None))
        {
            return false;
        }
        let given = self.assumed_by_bound(witness, member);
        match (&given, &self.assumed_by_code(witness, member)) {
            (Ok(given), Ok(own)) => matches!(self.by_implied(member, given, own), Ok(None)),
            _ => false,
        }
    }

    /// Whether a witness mentions one of the function's parameters. A mark depends even on a bound that is never called.
    fn takes_own_bound(&mut self, method: &Called<'a>) -> bool {
        let Some(mut pending) = self.witnesses_of(method) else {
            return true;
        };
        while let Some(witness) = pending.pop() {
            if self.is_assumed(&witness) {
                return true;
            }
            pending.extend_from_slice(&witness.parts);
        }
        false
    }

    fn stored_steps(
        &mut self,
        asked: &Asked<'a>,
        inner: &mut Vec<Asked<'a>>,
    ) -> Option<Vec<Step<'a>>> {
        if self
            .ranked_needs(&asked.0)
            .ok()?
            .iter()
            .any(|it| it.is_some())
        {
            return None;
        }

        let (mut steps, mut shared) = (Vec::new(), Vec::new());
        for (need, span, taken) in &self.needs_and_spans(&asked.0, asked.1).ok()? {
            if *taken > 0 {
                return None;
            }
            steps.push(match need {
                Need::Method(witness, member) => {
                    self.stored_method((witness, *member), *span, &mut shared, inner)?
                }
                _ => Step {
                    proof: self.stored_fact(need, *span)?,
                    binds: None,
                },
            });
        }
        Some(steps)
    }

    fn stored_method(
        &mut self,
        (witness, member): (&Type<'a>, Member<'a>),
        span: Span<'a>,
        shared: &mut Vec<Shared<'a>>,
        inner: &mut Vec<Asked<'a>>,
    ) -> Option<Step<'a>> {
        let (x, method) = (self.exprs, self.method_of(witness, member)?);
        if !self.can_be_stored(witness, member, &method) {
            return None;
        }

        let function = [
            self.contract(method.function),
            self.limited_generics(&method),
        ];
        let (offered, roams) = (
            self.is_offered(method.function),
            self.may_roam(method.function),
        );
        let rule = x.apply(
            x.call("stored_method", &function),
            &[x.refl(), x.refl(), offered, roams],
        );

        let needs = self.needs_and_spans(&method, span).ok()?;
        for earlier in shared.iter() {
            if is_identical(&earlier.witness, witness)
                && are_identical_needs(&earlier.needs, &needs)
            {
                return Some(Step {
                    proof: x.apply(rule, &[x.bound(earlier.binder)]),
                    binds: None,
                });
            }
        }

        let binder = x.fresh("bounds");
        shared.push(Shared {
            witness: witness.clone(),
            needs,
            binder,
        });
        inner.push(Asked(method, span));
        Some(Step {
            proof: x.apply(rule, &[x.bound(binder)]),
            binds: Some((x.call("sharing_stored", &function), binder)),
        })
    }

    fn stored_fact(&mut self, need: &Need<'a>, span: Span<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        match need {
            Need::FindsAlive(local) => Some(x.call(
                "stored_alive",
                &[x.refl(), self.alive_at_entry(local)?],
            )),
            Need::CanCall(_)
            | Need::CanCallPointer(_)
            | Need::GenericMethod(..)
            | Need::FamilyFact(..)
            | Need::FamilyMethod(..) => None,
            _ => {
                let shown = self.show_goal(Goal::Relaxed(need.clone(), span)).ok()?;
                Some(x.call("stored_fact", &[shown, x.refl()]))
            }
        }
    }

    /// `shown` has a proof for each step that binds one.
    fn all_stored(&self, mut steps: Vec<Step<'a>>, mut shown: Vec<Expr<'a>>) -> Option<Expr<'a>> {
        let x = self.exprs;
        let mut all = x.library("none_stored");
        while let Some(step) = steps.pop() {
            all = x.call("and_stored", &[step.proof, all]);
            if let Some((rule, binder)) = step.binds {
                all = x.apply(rule, &[shown.pop()?, x.lambda(binder, all)]);
            }
        }
        Some(all)
    }
}
