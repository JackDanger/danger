// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's method that is its trait's default body.
//!
//! It has no MIR, so the checker has nothing to follow. Its body only says how it would call the default,
//! and its lemma shows what that call would owe (`typing`'s `Proofs/Inherited.antt`).

use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::ghosts::Pick;
use crate::callees::recursion::Reached;
use crate::callees::relaxed::{CallLifetimes, substituted};
use crate::handles::{Callee, CalleeId, Statement};
use crate::items::Callable;
use crate::terms::expr::{Expr, Node, count, plus};
use crate::terms::refusals::Flaw;
use crate::{Role, Unsupported};
use goals::Library;
use types::{FunctionRef, Head, Lifetime, OwnerRef, Parameter, ParameterRef};

impl<'a> Builder<'a> {
    pub(crate) fn prove_inherited(&mut self) -> Result<(), Unsupported> {
        let (x, entry) = (self.exprs, self.exprs.the("entry"));
        self.note_hidden_slots();
        self.choose_for_types()?;
        self.choose_for_code()?;
        self.enter_arguments();

        let (called, mut keys) = self.call_of_default()?;
        let default = called.function;
        if default.summary().is_unconfined && !self.own.summary().is_unconfined {
            return self.unsupported("a call that may do any IO, under a contract that forbids it");
        }
        self.check_unconditional(&called)?;
        let rule = match self.reach_of(default)? {
            Reached::Lower => "by_lower_default",
            Reached::Partial => "by_partial_default",
            Reached::Cycle(_) => {
                return self.unsupported(
                    "a total or limited default body that needs an impl which inherits it; write that method in its impl",
                );
            }
        };

        let (limited, shown) = (self.limited_generics(&called), self.show_needs(&called)?);
        self.place_hidden_bounds(&called)?;
        keys.extend_from_slice(&self.own_lifetime_keys());
        let of_witnesses = std::mem::take(&mut self.calling.described.bounds);
        let outlive = self.outlive_by_own_bounds(&keys, &of_witnesses)?;
        let outlives = self.show_stated_bounds(&called, &keys)?;
        let goals = self.goals_of_default(&called);
        self.declare_goals();

        let numbers: Vec<Expr<'a>> = keys.iter().map(|key| x.number(*key)).collect();
        let own = [entry, x.list(&numbers)];
        let shown = x.given("outlive", outlive, self.at_bound_lifetimes(shown));
        let shown = x.given("lasts", x.call("own_regions_last", &own), shown);
        let shown = x.given(
            "during",
            x.field(x.field(entry, "token"), "lifetime"),
            shown,
        );
        let inherits = x.value(&[
            ("generics", self.at_bound_lifetimes(limited)),
            ("ghost", x.field(x.field(entry, "arguments"), "ghost")),
            ("is_same", x.refl()),
            ("outlives", outlives),
            ("roams", self.may_roam(default)),
            ("shown", shown),
            ("goals", x.function(&["ends", "required"], goals)),
            (
                "ensures",
                x.function(&["result", "ends", "ensured"], x.the("ensured")),
            ),
        ]);

        let inherits = x.given("regions", x.call("own_regions", &own), inherits);
        Ok(self.declare_inherited_lemma(rule, &called, inherits))
    }

    /// It is at the method's own lifetimes. Gives the key of each too, by position.
    fn call_of_default(&mut self) -> Result<(Called<'a>, Vec<u32>), Unsupported> {
        let (x, callee) = (self.exprs, self.only_callee()?);
        let Callee::Function(declared, given) = self.function.callee(callee) else {
            return Err(self.flawed(Flaw::OutOfStep));
        };
        let (default, given) = (
            self.called_function(declared, callee)?,
            self.function.terms(given),
        );

        let anywhere = self.at_any_lifetimes(default, &given);
        self.choose_for_call(&anywhere)?;
        self.calling.call_ghosts = Pick::fixed(self.own_ghosts());

        let (keys, mut regions) = (self.keys_for_default(default)?, Vec::new());
        for key in &keys {
            regions.push(if *key == 0 {
                x.list(&[])
            } else {
                x.list(&[x.number(*key)])
            });
        }
        self.calling.described = CallLifetimes::new(&regions);
        self.begin_callee();
        self.fix_bound_lifetimes(&given);
        Ok((self.at_any_lifetimes(default, &given), keys))
    }

    fn only_callee(&self) -> Result<CalleeId<'a>, Unsupported> {
        for point in self.function.body().points() {
            if let Statement::Call(_, callee, _) = self.function.statement(point) {
                return Ok(callee);
            }
        }
        Err(self.flawed(Flaw::OutOfStep))
    }

    /// Those of the trait's lifetimes, then of the method's, and then of the ones in the trait's types.
    fn keys_for_default(&mut self, default: Callable<'a>) -> Result<Vec<u32>, Unsupported> {
        let (mut terms, own, mut lifetimes) = (self.terms(), self.itself(), Vec::new());
        let given = terms.scope.own();
        let (_, at) = self.stated(terms.code_of(self.own.declared, &given))?;
        let (generics, variables) = (default.seen.item().generics(), self.first_variables());

        for region in &at.regions {
            let index = count(lifetimes.len());
            let is_static = may_be_static(default.declared, self.own.declared, index);
            lifetimes.push(if is_static {
                self.exprs.list(&[])
            } else {
                self.translate_region(&terms, *region, &own, &variables)
            });
        }
        if let OwnerRef::Impl(owner) = &self.own.declared.owner() {
            for lifetime in own
                .lifetimes
                .iter()
                .skip(owner.item().generics().lifetimes().len())
            {
                lifetimes.push(*lifetime);
            }
        }
        lifetimes.truncate(generics.lifetimes().len());

        for (value, parameter) in at.values.iter().zip(generics.parameters()) {
            if !matches!(parameter, Parameter::Witness(_)) {
                let ty = self.translate(&mut terms, value, &own, &variables);
                lifetimes.append(&mut self.lifetimes_in(&ty));
            }
        }

        let mut keys = Vec::new();
        for lifetime in &lifetimes {
            keys.push(match own.lifetimes.iter().position(|it| it == lifetime) {
                Some(index) => self.parameter_key(plus(count(index), 1)),
                None => 0,
            });
        }
        Ok(keys)
    }

    /// Those of the default's signature. Its `Self` has one lifetime, which here may be a meet.
    fn show_stated_bounds(
        &mut self,
        called: &Called<'a>,
        keys: &[u32],
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut bounds) = (self.exprs, self.call_bounds(called));
        let merges = self.add_hidden_bounds(called, &mut bounds)?;
        let each = self.outlive_by_own_bounds(keys, &bounds)?;
        Ok(x.call(
            "merged_bounds_hold",
            &[x.the("regions"), x.list(&merges), x.list(&bounds), each],
        ))
    }

    /// Proves these bounds between positions.
    fn outlive_by_own_bounds(
        &self,
        keys: &[u32],
        bounds: &[Expr<'a>],
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, own, mut proofs) = (self.exprs, self.own_bounds()?, Vec::new());
        for pair in bounds {
            let Node::Pair(first, second) = x.node(*pair) else {
                return Err(self.flawed(Flaw::OutOfStep));
            };

            let (shorter, longer) = (self.key_at(keys, first), self.key_at(keys, second));
            proofs.push(if longer == 0 {
                x.library("within_static")
            } else if shorter == longer {
                let lifetime = x.call("region_at", &[x.the("entry"), x.number(longer - 1)]);
                x.call("within_itself", &[lifetime])
            } else if let Some(it) = own
                .iter()
                .find(|it| it.keys.0 == shorter && it.keys.1 == longer)
            {
                it.proof
            } else if let Some(it) = own.iter().find(|it| it.keys.0 == 0 && it.keys.1 == longer) {
                x.call("within_in_turn", &[x.library("within_static"), it.proof])
            } else {
                return self.unsupported(
                    "an inherited default that needs an unwritten bound between lifetimes; write that method in its impl",
                );
            });
        }
        Ok(x.nested(&proofs, x.unit()))
    }

    /// Positions count from 1.
    fn key_at(&self, keys: &[u32], position: Expr<'a>) -> u32 {
        match self.exprs.node(position) {
            Node::Number(it) if it > 0 => keys.get((it - 1) as usize).copied().unwrap_or(0),
            _ => 0,
        }
    }

    fn goals_of_default(&mut self, called: &Called<'a>) -> Expr<'a> {
        let (mut values, mut decoded) = (Vec::new(), Vec::new());
        for it in &self.state.parameters {
            values.push(it.original.typed);
            decoded.push(it.original.decoded);
        }
        let goals = self.call_goals(called, called.function.item().name(), &values, &decoded);
        self.exprs.add(Node::LemmaProof(0, goals))
    }

    fn declare_inherited_lemma(
        &mut self,
        rule: &'static str,
        called: &Called<'a>,
        inherits: Expr<'a>,
    ) {
        let (x, answers) = (self.exprs, self.exprs.fresh("answers"));
        self.declare_subject(x.list(&[]));

        // These come before any call, so they can't mention one. Any lifetimes will do.
        let any = self.at_bound_lifetimes(self.generics_of(called));
        let any = substituted(x, any, &[(self.bounds_lifetime(), x.list(&[]))]);
        let any = x.given("regions", x.library("no_regions"), any);
        let inherits = x.given("needs", self.at_generics(x.bound(answers)), inherits);
        let proof = x.value(&[
            ("has_its_id", x.refl()),
            ("starts", x.constantly(x.refl())),
            ("has_terms", x.constantly(x.refl())),
            ("some_generics", x.function(&["generics"], any)),
            ("it", x.function(&["entry"], inherits)),
        ]);

        let default = self.import(&self.own_planned().cite(Library::Goals, "default"), &[]);
        let goal = x.call("InheritedGoalOf", &[self.subject(), default]);
        let ty = self.in_any_setting(x.pi(answers, self.for_any_generics(self.needs_type()), goal));
        let proof = x.call(
            rule,
            &[self.subject(), self.contract(called.function), proof],
        );
        self.declare_as(
            self.own_name("lemma"),
            Role::Lemma,
            ty,
            x.lambda(answers, proof),
        );
    }
}

/// A default that says `where Self: 'static` has its trait's methods forever, so it needs its trait at
/// `'static`. An impl can call it there, if the header names neither that lifetime nor an associated type.
fn may_be_static(default: FunctionRef<'_>, heir: FunctionRef<'_>, index: u32) -> bool {
    let item = default.item();
    let mut types = vec![default.ty()];
    for parameter in item
        .parameters()
        .iter()
        .skip(item.generics().inherited() as usize)
    {
        if let ParameterRef::Witness(bound) = parameter {
            types.push(bound.ty);
        }
    }
    for ty in types {
        let mut walk = ty.parts();
        while let Some(part) = walk.next() {
            if part.lifetimes().contains(&Lifetime::Declared(index))
                || matches!(part.head(), Head::Part(_))
            {
                return false;
            }
        }
    }
    default.needs_static_self() && is_only_given_to_trait(heir, index)
}

/// Whether a method's impl has that lifetime of its trait in none of its types or bounds.
fn is_only_given_to_trait(method: FunctionRef<'_>, index: u32) -> bool {
    if let OwnerRef::Impl(owner) = method.owner()
        && let Some(it) = owner.with_trait()
        && let Some(lifetime) = it.bound.ty.lifetimes().get(index as usize)
    {
        let mut types = Vec::new();
        for ty in it.bound.ty.children() {
            types.push(ty);
        }
        for parameter in owner.item().parameters() {
            if let ParameterRef::Witness(bound) = parameter {
                types.push(bound.ty);
            }
        }

        for ty in types {
            let mut walk = ty.parts();
            while let Some(part) = walk.next() {
                if part.lifetimes().contains(lifetime) {
                    return false;
                }
            }
        }
    }
    true
}
