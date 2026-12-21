// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's generic methods: calling one through a bound, and showing that an impl has one.

mod for_all;
mod given;
mod picking;

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::callees::recursion::Reached;
use crate::callees::relaxed::Span;
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::handles::Ty;
use crate::items::{Callable, Member, members_of};
use crate::terms::expr::{Binder, Expr, count};
use crate::terms::instances::Type;
use statements::{Constraint, Terms};
use std::sync::Arc;
use types::{FunctionRef, Head, HeadRef, ItemRef, OwnerRef, ParameterRef, TraitRef, TypeRef};

/// The function's generics also have those of this member of a witness's trait.
#[derive(Drop)]
pub(crate) struct Picking<'a> {
    pub(crate) member: ItemRef<'a>,
    pub(crate) witness: Type<'a>,
    /// The function's, with this picking and those around it.
    scope: Terms<'a>,
    /// Those in their witnesses. That scope's variables end with them.
    pub(crate) lifetimes: Vec<Expr<'a>>,
}

pub(crate) const LEADS_BACK: &str =
    "a generic method that needs one of its own bound's generic methods, which leads back to it";

const KEYED_BY_DEFAULTS: &str =
    "giving a generic method a type that is keyed by one of its own bounds, which has only its default members there";

/// A generic method keeps what its arguments' methods guarantee, and a family's methods don't.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) enum GivenTo {
    Method,
    Family,
}

/// A method that a generic member is given, with the proof that it can be called.
#[derive(Drop)]
pub(crate) struct Weakened<'a> {
    witness: Type<'a>,
    member: Member<'a>,
    fixed: Vec<Expr<'a>>,
    span: Span<'a>,
    strong: Expr<'a>,
    to: GivenTo,
    is_exact: bool,
}

/// An impl's generic method, whose bounds are being shown.
#[derive(Clone, Copy)]
pub(crate) struct ImplMethod<'a> {
    variable: Binder<'a>,
    function: Expr<'a>,
    generics: Expr<'a>,
    provides: Expr<'a>,
    /// Where each of its needs is among those that it is given.
    positions: Expr<'a>,
    /// That the function has the contract that is asked for.
    serves: Expr<'a>,
    assumed: Expr<'a>,
    to: GivenTo,
}

/// What a generic member's callers have to meet, and its span.
#[derive(Clone, Drop)]
pub(crate) struct Given<'a> {
    needs: Arc<Vec<(Need<'a>, Span<'a>)>>,
    span: Span<'a>,
}

/// Its trait, if this is a trait's generic method.
pub(crate) fn owner_of_generic<'a>(function: FunctionRef<'a>) -> Option<TraitRef<'a>> {
    match function.owner() {
        OwnerRef::Trait(owner, _) if statements::is_generic_method(function) => Some(owner),
        _ => None,
    }
}

/// Whether its signature has a keyed type at such a bound. That type's name then has another invariant.
fn is_keyed_by_defaults(method: FunctionRef<'_>) -> bool {
    let mut walk = method.ty().parts();
    while let Some(part) = walk.next() {
        if let HeadRef::Named(data) = part.head_ref()
            && data.get().keeps_invariants()
            && names_bound_at_defaults(method.item(), part)
        {
            return true;
        }
    }
    false
}

fn names_bound_at_defaults(method: ItemRef<'_>, ty: TypeRef<'_>) -> bool {
    let (parameters, mut walk) = (method.parameters(), ty.parts());
    while let Some(part) = walk.next() {
        if let Head::Parameter(index) = part.head()
            && index >= method.generics().inherited()
            && let Some(ParameterRef::Witness(bound)) = parameters.get(index as usize)
        {
            let mut all = bound.of.implied_bounds();
            all.push(*bound);
            for it in &all {
                if !it.of.get().is_marker() && !statements::has_picked_ghosts(it.of) {
                    return true;
                }
            }
        }
    }
    false
}

impl<'a> Builder<'a> {
    /// Those of a trait's generic method, without the trait's.
    fn own_needs(&mut self, called: &Called<'a>) -> Result<Vec<(Need<'a>, Span<'a>)>, Unsupported> {
        // A bound ignores the trait's `#[may_dangle]`, since an impl may lack it.
        let (mut terms, mut needs) = (self.scope_of(called.function)?, Vec::new());
        terms.unused_bounds.clear();
        for (need, span, _) in self.needs_in_scope(terms, called, Span::TheCall)? {
            needs.push((need, span));
        }
        self.only_own(called, needs)
    }

    /// `all` has one for each of its needs.
    fn only_own<T: Drop>(&self, called: &Called<'a>, all: Vec<T>) -> Result<Vec<T>, Unsupported> {
        let (method, mut own) = (called.function.declared, Vec::new());
        let are_own = match owner_of_generic(method) {
            Some(owner) => self.own_constraints_of(method, owner),
            None => None,
        };
        let Some(are_own) = are_own else {
            return self.unsupported("this generic method");
        };

        for (need, is_own) in all.into_iter().zip(are_own) {
            if is_own {
                own.push(need);
            }
        }
        Ok(own)
    }

    /// Each of a witness's counted methods, with none of its own arguments. It stands for its two members.
    pub(crate) fn marked_methods(&mut self, witness: &Type<'a>) -> Option<Vec<Called<'a>>> {
        let ((of, of_trait), mut all) = (self.trait_of(witness)?, Vec::new());
        let counted = statements::counted_methods(self.plan.summaries(), of);
        let left_out = self.unassumed_of(witness);
        for member in members_of(of) {
            if !statements::is_among(&counted, member.declared)
                || statements::is_among(&left_out, member.declared)
            {
                continue;
            }
            let (found, arguments, bound) = match witness.named {
                HeadRef::Impl(owner) => (member.given_by(owner)?, witness.parts.clone(), None),
                _ => (
                    member.declared,
                    of_trait.clone(),
                    Some((witness.clone(), member.index)),
                ),
            };
            all.push(Called {
                function: self.callable(found).ok()?,
                lifetimes: witness.lifetimes.clone(),
                arguments,
                bound,
            });
        }
        Some(all)
    }

    // Calling one

    /// The lifetimes in a method's own arguments go by position, after those in its trait's.
    pub(crate) fn general_method(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        given: &[Ty<'a>],
    ) -> Option<Called<'a>> {
        if given.is_empty() {
            return self.method_of(witness, member);
        }
        let (_, mut of_trait) = self.trait_of(witness)?;
        let declared = member.declared.item().generics();

        let mut in_trait = Vec::new();
        of_trait.pop();
        for ty in &of_trait {
            in_trait.append(&mut self.lifetimes_in(ty));
        }
        let used = declared.lifetimes().len() + in_trait.len();

        let own = self.general_arguments(declared, declared.inherited() as usize, given, used);
        let mut called = self.method_at(witness, member, &own)?;
        self.fit_witnesses(
            called.function.item(),
            &called.lifetimes,
            called.function.levels,
            &mut called.arguments,
        );
        Some(called)
    }

    /// `position` is that of the function's own constraint.
    pub(crate) fn generic_meaning(
        &mut self,
        called: &Called<'a>,
        need: &Need<'a>,
        position: Expr<'a>,
        constraint: &Constraint<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, given) = (self.exprs, self.own_needs(called)?);
        self.check_can_give(called, &given)?;
        if is_keyed_by_defaults(called.function.declared) {
            self.doubt = self.doubt.or(Some(KEYED_BY_DEFAULTS));
        }
        if (self.is_total() || self.own.summary().never_panics)
            && (given
                .iter()
                .any(|it| matches!(it.0, Need::GenericMethod(..)))
                || self.counts_generic_method(called.function.declared))
        {
            return self.unsupported(
                "a call that has to end or not panic, of a generic method that is given another",
            );
        }
        let all = self.ranked_needs(called)?;
        let ranked = self.only_own(called, all)?;
        let are_exact = self.only_own(called, self.exact_needs(called.function)?)?;
        let own = self.show_own_at(position, constraint, need, Span::TheCall)?;
        let lifetimes = x.list(&self.own_instance(position, need).unwrap_or(Vec::new()));
        let shown = self.show_goal(Goal::WithGiven(
            own,
            GivenTo::Method,
            given,
            ranked,
            are_exact,
        ))?;
        let shown = self.at_bound_lifetimes(shown);
        self.place_hidden_bounds(called)?;
        let (arguments, ghosts) = self.picking(called)?;
        Ok(x.call(
            "generic_callee",
            &[
                self.own_givens(),
                position,
                x.function(&["regions"], self.at_bound_lifetimes(lifetimes)),
                x.function(&["regions"], self.at_bound_lifetimes(arguments)),
                x.function(&["regions"], self.at_bound_lifetimes(ghosts)),
                self.picked(called),
                self.positions(called),
                self.fixed_lifetimes(),
                x.list(&self.calling.described.bounds),
                x.constantly(x.refl()),
                x.constantly(x.refl()),
                x.constantly(x.constantly(x.refl())),
                x.function(
                    &["regions", "during", "lasts", "outlive"],
                    self.at_bound_lifetimes(shown),
                ),
            ],
        ))
    }

    /// The checker has to see that what MIR passes for these doesn't depend on any lifetime.
    pub(crate) fn check_erased(&self, own: &[Type<'a>]) -> Result<(), Unsupported> {
        if self.needs_erasing(own) {
            return self.unsupported("giving a generic associated type another that has a lifetime");
        }
        Ok(())
    }

    /// The logic's `Picked`, and its bounds' ghost members.
    fn picking(&self, called: &Called<'a>) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (mut terms, mut variables) = (self.terms(), self.first_variables());
        let at = self.evaluate_all(
            &mut terms,
            &called.lifetimes,
            called.function.levels,
            &called.arguments,
            &mut variables,
        )?;
        match self.tried(terms.picked_by_call(called.function.item(), &at)) {
            Some((arguments, ghosts)) => Ok((
                self.import(&arguments, &variables),
                self.import(&ghosts, &variables),
            )),
            _ => self.unsupported("these arguments of a generic member"),
        }
    }

    // Showing one

    pub(crate) fn show_generic_method(
        &mut self,
        witness: &Type<'a>,
        declared: Member<'a>,
        span: Span<'a>,
        shared: Option<&(Expr<'a>, Called<'a>)>,
    ) -> Showing<'a> {
        let need = Need::GenericMethod(witness.clone(), declared);
        if let Some((position, constraint)) = self.own_constraint(&need) {
            let own = self.show_own_at(position, &constraint, &need, span)?;
            return Ok(Next::Shown(self.generic_by_implied(witness, declared, own)?));
        }
        let x = self.exprs;
        let is_counted = statements::is_counted(self.plan.summaries(), declared.declared);
        let serves = if is_counted {
            x.call("with_its_marks", &[self.identity()])
        } else {
            self.without_marks(x.the("ensured"), x.unit())
        };
        if shared.is_none()
            && !self.calling.picking.is_empty()
            && self.may_cite_earlier(&need, span)
        {
            let goal = Goal::ByImpl(witness.clone(), declared, span, serves);
            let then = Then::KeepAlone(witness.clone(), declared);
            return Ok(Next::After(vec![goal], then));
        }
        self.show_by_impl(witness, declared, span, serves, shared)
    }

    /// The logic's `Serves`, from proofs of the weaker clause and the wider limit.
    fn without_marks(&self, weaker: Expr<'a>, wider: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let kept = x.function(&["ghost", "this", "passed", "returned", "ensured"], weaker);
        let allowed = x.function(&["ghost", "this", "passed", "operation", "allowed"], wider);
        let same = self.identity();
        x.call("without_marks", &[same, same, kept, allowed])
    }

    pub(crate) fn show_by_impl(
        &mut self,
        witness: &Type<'a>,
        declared: Member<'a>,
        span: Span<'a>,
        serves: Expr<'a>,
        shared: Option<&(Expr<'a>, Called<'a>)>,
    ) -> Showing<'a> {
        if self.root_of(witness).is_some() {
            return self.unsupported(
                "a generic method, such as `hash`, of a bound on an associated type that takes types",
            );
        }
        if self.is_assumed(witness) {
            return self.unsupported(LEADS_BACK);
        }
        let Some((_, mut arguments)) = self.trait_of(witness) else {
            return self.unsupported("a bound whose method is built in");
        };

        let member = self.callable_at(declared.declared, &self.levels_of_trait(witness))?;
        let (variable, own) = self.begin_picking(member.item(), witness);
        arguments.extend_from_slice(&own);

        let Some(mut method) = self.method_at(witness, declared, &own) else {
            return self.unsupported("a bound whose generic method has a default body");
        };
        self.check_signature(method.function, declared)?;
        let mut lifetimes = self.call_lifetimes(0..member.item().generics().lifetimes().len());
        self.put_picked_lifetimes(member.item(), &mut lifetimes);
        self.put_picked_lifetimes(method.function.item(), &mut method.lifetimes);
        let of_trait = Called {
            function: member,
            lifetimes,
            arguments,
            bound: None,
        };
        let given = self.own_needs(&of_trait)?;
        self.check_takes_as_given(&of_trait, &method, &given)?;

        let assumed = self.assumed_by_generic(witness, declared, (&of_trait, &method))?;
        self.by_impl_method(
            &method,
            (variable, assumed),
            given,
            span,
            (GivenTo::Method, serves),
            shared,
        )
    }

    /// `shown_by_impl` ends the picking.
    pub(crate) fn by_impl_method(
        &mut self,
        method: &Called<'a>,
        (variable, assumed): (Binder<'a>, Expr<'a>),
        given: Vec<(Need<'a>, Span<'a>)>,
        span: Span<'a>,
        (to, serves): (GivenTo, Expr<'a>),
        shared: Option<&(Expr<'a>, Called<'a>)>,
    ) -> Showing<'a> {
        self.check_exact(method)?;
        let (are_given, positions) = self.given_positions(method, &given)?;
        let found = ImplMethod {
            positions,
            serves,
            variable,
            assumed,
            function: self.contract(method.function),
            generics: self.generics_of(method),
            provides: match to {
                GivenTo::Method => self.has_triples(method.function)?,
                GivenTo::Family => self.is_provided(method.function)?,
            },
            to,
        };
        if let Some((proof, plain)) = shared
            && self.needs_the_same(method, &are_given, plain)?
        {
            return Ok(Next::Shown(self.shown_by_impl(found, &[*proof])));
        }

        let bounds = match to {
            GivenTo::Method => vec![Goal::NotGiven(method.clone(), span, are_given)],
            GivenTo::Family => self.all_entailed(
                method,
                &Given {
                    needs: Arc::new(given),
                    span,
                },
            )?,
        };
        Ok(Next::After(bounds, Then::ImplMethod(found)))
    }

    pub(crate) fn shown_by_impl(
        &mut self,
        method: ImplMethod<'a>,
        bounds: &[Expr<'a>],
    ) -> Expr<'a> {
        let x = self.exprs;
        let ghosts = x.common(&statements::ghosts_variable(self.calling.picking.len()));
        let covered = match (method.to, bounds) {
            (GivenTo::Method, [others]) => x.value(&[
                ("positions", method.positions),
                ("are_given", self.identity()),
                ("others", *others),
            ]),
            _ => self.each_entailed(bounds),
        };
        let discharging = ("RattleDescriptions.Linking.Refinement", "has_discharging");
        let same = match method.to {
            GivenTo::Method => self.identity(),
            GivenTo::Family => x.refl(),
        };
        let mut fields = vec![
            ("function", method.function),
            (
                "generics",
                x.lambda(method.variable, x.lambda(ghosts, method.generics))
            ),
            ("weakens", self.is_used(discharging, &[])),
            ("exists", x.constantly(same)),
            ("is_found", x.constantly(x.constantly(same))),
            ("is_it", x.constantly(x.constantly(method.serves))),
            ("provides", method.provides),
            (
                "bounds",
                x.lambda(method.variable, x.lambda(ghosts, covered)),
            ),
        ];
        self.calling.picking.pop();
        if method.to != GivenTo::Family {
            fields.push((
                "assumed",
                x.lambda(method.variable, x.lambda(ghosts, method.assumed)),
            ));
            fields.push(("is_plain", x.constantly(x.constantly(same))));
            let has_height = x.constantly(x.constantly(x.refl()));
            let parts = [x.unit(), x.value(&fields), has_height];
            return self.by_evidence(x.call("from_generic_method", &parts));
        }
        fields.push(("is_partial", x.refl()));
        x.call("generic_impl_method", &[x.unit(), x.value(&fields)])
    }

    fn has_triples(&mut self, callee: Callable<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, reach) = (self.exprs, self.reach_of(callee)?);
        let function = [self.contract(callee), self.may_roam(callee)];
        let is_lower = reach.is_lower();
        let rule = match reach {
            Reached::Lower => x.call("triples_if_lower", &function),
            Reached::Partial => {
                self.rule_out_debts();
                x.apply(
                    x.apply(self.triples_if_partial(), &function),
                    &[self.never_total()],
                )
            }
            Reached::Cycle(_) => {
                return self.unsupported("a generic member that needs an impl which calls back");
            }
        };
        let used = self.is_called(callee, function[0], is_lower);
        let proof = x.apply(rule, &[used]);
        if !self.has_one_entry() {
            return Ok(proof);
        }
        let claim = ("RattleChecker.Generics.GenericImpls", "HasTriplesIfMet");
        Ok(self.found_once(claim, &[self.own_givens(), function[0]], proof))
    }

    fn is_provided(&self, callee: Callable<'a>) -> Result<Expr<'a>, Unsupported> {
        let rule = match self.reach_of(callee)? {
            Reached::Lower => "provided_lower",
            Reached::Partial => "provided_partially",
            Reached::Cycle(_) => {
                return self.unsupported("a generic member that needs an impl which calls back");
            }
        };
        Ok(
            self.exprs.call(
                rule,
                &[
                    self.contract(callee),
                    self.may_roam(callee),
                    self.is_offered(callee),
                ],
            ),
        )
    }

    /// The last need comes first.
    fn all_entailed(
        &mut self,
        called: &Called<'a>,
        given: &Given<'a>,
    ) -> Result<Vec<Goal<'a>>, Unsupported> {
        let (mut ranked, mut goals) = (self.ranked_needs(called)?, Vec::new());
        for (need, span, taken) in self.needs_and_spans(called, Span::TheCall)?.iter().rev() {
            let it = ranked.pop().unwrap_or(None);
            goals.push(self.entailment(need, it, *taken, *span, given)?);
        }
        Ok(goals)
    }

    pub(crate) fn each_entailed(&self, last_first: &[Expr<'a>]) -> Expr<'a> {
        let mut shown = self.exprs.unit();
        for one in last_first {
            shown = self.exprs.pair(*one, shown);
        }
        shown
    }

    /// That a need is met if the given ones are.
    pub(crate) fn entailed(
        &mut self,
        need: &Need<'a>,
        span: Span<'a>,
        given: &Given<'a>,
    ) -> Showing<'a> {
        let x = self.exprs;
        if let Some(position) = self.position_in_given(need, span, &given.needs) {
            let arguments = [x.number(count(position)), x.refl()];
            return Ok(Next::Shown(x.call("entailed_as_given", &arguments)));
        }

        let anyway = Goal::Relaxed(need.clone(), span.within(given.span));
        if let Need::Method(witness, member) = need
            && !self.is_assumed(witness)
        {
            return self.entailed_method(witness, *member, span, given);
        }
        if let Need::Part(witness, index) = need
            && let Some(proof) = self.entailed_part(witness, *index, given)?
        {
            return Ok(Next::Shown(proof));
        }
        if let Need::FindsAlive(_) = need {
            return Ok(Next::Shown(x.call("entailed_alive", &[x.refl()])));
        }
        if let (Need::TypeLives(ty), Span::TheCall) = (need, span)
            && !self.is_assumed(ty)
            && let Ok((rule, parts)) = self.entailed_by_marks(ty)
        {
            let mut goals = Vec::new();
            for part in parts.iter().rev() {
                goals.push(Goal::Entailed(part.clone(), span, given.clone()));
            }
            if parts.iter().any(|it| self.position_in_given(it, span, &given.needs).is_some()) {
                return Ok(Next::After(goals, Then::EntailedMethod(rule)));
            }
        }
        Ok(Next::After(vec![anyway], Then::Fact("entailed_anyway")))
    }

    /// If it comes from the given parts.
    fn entailed_part(
        &mut self,
        witness: &Type<'a>,
        index: u32,
        given: &Given<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let (x, mut parts) = (self.exprs, Vec::new());
        for (position, (need, _)) in given.needs.iter().enumerate() {
            if let Need::Part(..) = need {
                let proof = x.apply(x.the("given"), &[x.number(count(position))]);
                parts.push((need.clone(), proof));
            }
        }
        if !self.comes_from_given(witness, index, &parts)? {
            return Ok(None);
        }

        let proof = self.show_part_given(witness, index, self.premises(), &parts)?;
        Ok(Some(x.call("entailed_part", &[x.unit(), x.function(&["given"], proof)])))
    }

    fn entailed_method(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        span: Span<'a>,
        given: &Given<'a>,
    ) -> Showing<'a> {
        let (Some(method), Span::TheCall) = (self.method_of(witness, member), span) else {
            return self.unsupported("this bound of an impl that has a generic member");
        };
        self.check_signature(method.function, member)?;
        let rule = self.exprs.call(
            "entailed_method",
            &[
                self.contract(method.function),
                self.generics_of(&method),
                self.exprs.refl(),
                self.exprs.refl(),
                self.is_provided(method.function)?,
            ],
        );
        Ok(Next::After(
            self.all_entailed(&method, given)?,
            Then::EntailedMethod(rule),
        ))
    }
}

fn is_same_lifetime<'a>(one: &Need<'a>, other: &Need<'a>) -> bool {
    matches!((one, other), (Need::Lasts(a), Need::Lasts(b)) if a == b)
}
