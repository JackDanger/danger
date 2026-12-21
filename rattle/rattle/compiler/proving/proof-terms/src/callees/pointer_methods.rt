// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function pointer that meets an `Fn`, `FnMut` or `FnOnce` bound.
//!
//! Such a witness has the pointer's type and the bound's tuple of arguments. Here that tuple keeps the
//! lifetimes that the bound is for all of.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::implied::Pairs;
use crate::callees::bounds::{Called, Need};
use crate::callees::objects::Listed;
use crate::callees::relaxed::Span;
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::items::Member;
use crate::terms::expr::{Expr, Node, count};
use crate::terms::instances::{Outline, Type};
use crate::terms::refusals::Flaw;
use goals::{Offer, PointerMethod, Reach, Use};
use statements::{Terms, Value};
use types::{Head, HeadRef, OwnerRef};

#[derive(Drop)]
pub(crate) struct AsClosure<'a> {
    method: PointerMethod,
    pub(crate) pointer: Type<'a>,
    /// How many lifetimes the pointer binds.
    binds: u32,
    arguments: Type<'a>,
}

/// It is `None` for any other witness.
pub(crate) fn as_closure<'a>(witness: &Type<'a>) -> Option<AsClosure<'a>> {
    let (HeadRef::BuiltIn(of), [pointer, arguments]) = (witness.named, witness.parts.as_slice())
    else {
        return None;
    };
    let Head::Function { binds, .. } = pointer.head else {
        return None;
    };
    Some(AsClosure {
        method: PointerMethod::new(of.item(), count(arguments.parts.len()))?,
        pointer: pointer.clone(),
        binds,
        arguments: arguments.clone(),
    })
}

/// How many come before the bound's.
fn own_lifetimes(member: Member<'_>) -> u32 {
    count(statements::late_lifetimes(member.declared.item()).len())
}

impl<'a> Builder<'a> {
    /// What a call passes for one of its callee's bounds.
    pub(crate) fn witness_for(
        &mut self,
        terms: &mut Terms<'a>,
        bound: &Value<'a>,
        called: &Called<'a>,
    ) -> Result<Type<'a>, Unsupported> {
        let witness = self.at_arguments(terms, bound, called);
        if as_closure(&witness).is_none() {
            return Ok(witness);
        }

        let ((_, at), outer) = (
            self.stated(terms.scope.bound_of(bound))?,
            self.function_depth,
        );
        let mut parts = Vec::new();
        self.function_depth = outer.saturating_add(1);
        for argument in at.values.iter().take(2) {
            parts.push(self.at_arguments(terms, argument, called));
        }
        self.function_depth = outer;
        Ok(self.for_arguments(&witness, parts))
    }

    /// The same for one of a `dyn`'s bounds.
    pub(crate) fn witness_for_listed(
        &self,
        listed: &Listed<'a>,
        hidden: &Type<'a>,
        witness: &Type<'a>,
    ) -> Type<'a> {
        match listed.bound.parts.first() {
            Some(arguments) if as_closure(witness).is_some() => self.for_arguments(
                witness,
                vec![hidden.clone(), arguments.clone()],
            ),
            _ => witness.clone(),
        }
    }

    /// The trait's method at this witness, whose clauses are the pointer's.
    pub(crate) fn declared_method(&self, listed: &Listed<'a>, witness: &Type<'a>) -> Called<'a> {
        let mut arguments = witness.parts.clone();
        arguments.push(witness.clone());
        Called {
            function: listed.method,
            lifetimes: self.call_lifetimes(0..listed.member().lifetime_count()),
            arguments,
            bound: None,
        }
    }

    pub(crate) fn for_arguments(&self, witness: &Type<'a>, parts: Vec<Type<'a>>) -> Type<'a> {
        let outline = Outline {
            head: witness.named,
            lifetimes: Vec::new(),
            levels: witness.levels.clone(),
        };
        self.formed(outline, parts)
    }

    /// Any lifetime that the bound fixes, and the pointer binds, has to last. So do its signature's types.
    pub(crate) fn show_pointer_method(
        &mut self,
        it: &AsClosure<'a>,
        member: Member<'a>,
        span: Span<'a>,
    ) -> Showing<'a> {
        self.check_unmarked(&it.pointer)?;
        let (x, id) = (self.exprs, it.method.id());
        let offer = if self
            .planned
            .uses()
            .contains(&Use::Calls(id, Offer::Plain, Reach::Lower, 0))
        {
            x.call("first_offer", &[x.refl()])
        } else {
            self.rule_out_debts();
            x.call("second_offer", &[x.pair(self.never_total(), x.refl())])
        };

        let (forwarding, others) = self.forwarding(it, member);
        let can_call = Need::CanCallPointer(it.pointer.clone());
        let mut goals = vec![Goal::Relaxed(can_call, span)];
        for lifetime in &others {
            goals.push(Goal::Relaxed(Need::Lasts(*lifetime), span));
        }
        for ty in self.signature_types(&it.pointer)? {
            goals.push(Goal::Relaxed(Need::TypeLives(ty), span));
        }
        let rule = x.apply(
            self.import(
                &PointerMethod::lemma("pointer_meets").apply(it.method.term()),
                &[],
            ),
            &[
                forwarding,
                x.constantly(x.constantly(x.refl())),
                self.follows_pointer(it),
                x.refl(),
                x.refl(),
                offer,
            ],
        );
        Ok(Next::After(goals, Then::PointerMethod(rule)))
    }

    /// What its signature implies, at the bound's lifetimes.
    pub(crate) fn assumed_by_pointer(
        &self,
        it: &AsClosure<'a>,
        member: Member<'a>,
    ) -> Result<Pairs<'a>, Unsupported> {
        let mut picked = Vec::new();
        for lifetime in self.called_at(it) {
            picked.push(match self.exprs.node(lifetime) {
                Node::HigherRanked(_, index) => self.lifetime_of_call(own_lifetimes(
                    member,
                ).saturating_add(index)),
                _ => lifetime,
            });
        }
        self.implied_by_pointer(&it.pointer, &picked)
    }

    /// The logic's `Follows`.
    fn follows_pointer(&self, it: &AsClosure<'a>) -> Expr<'a> {
        let (x, ensured) = (self.exprs, self.exprs.the("ensured"));
        let promised = if it.method.changes_its_receiver() {
            x.lifted(x.pair(x.lowered(x.field(ensured, "0")), x.field(ensured, "1")))
        } else {
            ensured
        };
        x.function(
            &["picked", "this", "arguments"],
            x.pair(
                x.function(&["required"], x.the("required")),
                x.function(&["returned", "ensured"], promised),
            ),
        )
    }

    pub(crate) fn shown_pointer_method(&self, rule: Expr<'a>, each: &[Expr<'a>]) -> Expr<'a> {
        self.exprs.apply(rule, &[self.all_in_turn(each)])
    }

    /// How many of the bound's lifetimes each call picks.
    pub(crate) fn picked_for_pointer(&self, it: &AsClosure<'a>) -> u32 {
        let mut picked = 0u32;
        for lifetime in self.called_at(it) {
            if let Node::HigherRanked(_, index) = self.exprs.node(lifetime) {
                picked = picked.max(index.saturating_add(1));
            }
        }
        picked
    }

    /// A call of the method by its name, with its `CalleeMeaning`. The call gives every lifetime.
    pub(crate) fn call_as_closure(
        &mut self,
        it: &AsClosure<'a>,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Result<(Called<'a>, Expr<'a>), Unsupported> {
        let found = self.trait_of(witness);
        let (of, mut arguments) = self.found(found, Flaw::NoConstraint)?;
        arguments.pop();
        arguments.push(witness.clone());
        let called = Called {
            function: self.callable_at(member.declared, &self.levels_of_trait(witness))?,
            lifetimes: self.call_lifetimes(0..member.lifetime_count()),
            arguments,
            bound: None,
        };

        let shown = self.show_goal(Goal::Method(witness.clone(), member, Span::TheCall))?;
        let x = self.exprs;
        let method = [
            self.own_givens(),
            x.function(&["regions"], self.concrete(witness)),
            x.add(Node::Number(of.id().to_bits())),
            x.number(member.index),
            x.function(&["regions"], self.pointer_code(it, member, 0)),
        ];
        let rest = [
            self.picked(&called),
            self.positions(&called),
            self.fixed_lifetimes(),
            x.list(&self.calling.described.bounds),
            x.function(&["regions", "during", "lasts", "outlive"], shown),
        ];
        Ok((called, x.apply(x.call("method_callee", &method), &rest)))
    }

    /// What such a call gives, which may have the lifetimes that it passes.
    pub(crate) fn result_as_closure(&self, called: &Called<'a>) -> Option<Type<'a>> {
        let witness = called.arguments.last()?;
        let (OwnerRef::Trait(of, _), HeadRef::BuiltIn(met)) = (
            called.function.declared.owner(),
            witness.named,
        ) else {
            return None;
        };
        let it = as_closure(witness).filter(|_| of.id() == met.id())?;
        Some(self.opened(it.pointer.parts.first()?, 0, &self.called_at(&it)))
    }

    /// The method's `Callable`, for a bound that `binds` this many lifetimes.
    pub(crate) fn pointer_code(
        &self,
        it: &AsClosure<'a>,
        member: Member<'a>,
        binds: u32,
    ) -> Expr<'a> {
        let x = self.exprs;
        let bound = x.apply(
            self.import(&PointerMethod::lemma("with_lifetimes"), &[]),
            &[x.number(own_lifetimes(member).saturating_add(binds))],
        );
        let at_bound = self.forwarding(it, member).0;
        let proofs = base::ItemPath::root("RattleGlue").child("Proofs");
        let method = x.apply(
            x.global(&proofs.child("HiddenPointers"), "with_its_clauses"),
            &[
                self.import(&it.method.term(), &[]),
                x.apply(at_bound, &[bound]),
                x.function(&["picked", "this", "arguments", "returned"], x.refl()),
            ],
        );
        x.apply(
            self.import(
                &PointerMethod::definition("forwarding").apply(it.method.term()),
                &[],
            ),
            &[x.apply(at_bound, &[method])],
        )
    }

    /// The logic's `Forwarding`, given the bound's `Callable`, and then its `others`.
    fn forwarding(&self, it: &AsClosure<'a>, member: Member<'a>) -> (Expr<'a>, Vec<Expr<'a>>) {
        let (x, mut others, mut positions) = (self.exprs, Vec::new(), Vec::new());
        let own = own_lifetimes(member);

        for lifetime in self.called_at(it) {
            let (list, index) = match x.node(lifetime) {
                Node::HigherRanked(_, index) => ("in_bound", own.saturating_add(index)),
                _ => {
                    let index = count(others.len());
                    others.push(lifetime);
                    ("in_others", index)
                }
            };
            positions.push(x.apply(
                self.import(&PointerMethod::definition(list), &[]),
                &[x.number(index)],
            ));
        }

        let term = x.apply(
            self.import(&PointerMethod::lemma("forwarding_to"), &[]),
            &[
                self.type_name(&it.pointer),
                x.list(&others),
                x.list(&positions),
            ],
        );
        (term, others)
    }

    /// What the bound's arguments have for each lifetime that the pointer binds.
    fn called_at(&self, it: &AsClosure<'a>) -> Vec<Expr<'a>> {
        let (mut found, mut pairs) = (vec![self.exprs.list(&[]); it.binds as usize], Vec::new());
        for (declared, actual) in it
            .pointer
            .parts
            .iter()
            .skip(1)
            .zip(it.arguments.parts.iter())
        {
            pairs.push((declared, actual, 0u32));
        }

        while let Some((declared, actual, depth)) = pairs.pop() {
            let inner = depth.saturating_add(declared.head.binds_lifetimes() as u32);
            for (bound, lifetime) in declared.lifetimes.iter().zip(actual.lifetimes.iter()) {
                if let Node::HigherRanked(its_depth, index) = self.exprs.node(*bound)
                    && its_depth == inner
                    && let Some(slot) = found.get_mut(index as usize)
                {
                    *slot = *lifetime;
                }
            }
            for (one, other) in declared.parts.iter().zip(actual.parts.iter()) {
                pairs.push((one, other, inner));
            }
        }
        found
    }
}
