// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Showing that a thread local which a callee needs is alive.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::reused::OTHER_GIVENS;
use crate::callees::bounds::{Called, Need};
use crate::callees::recursion::replaced;
use crate::callees::relaxed::substituted;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, count};
use crate::terms::refusals::Flaw;
use statements::{name_of, order_of, stage_of, use_of, used_below};
use types::FullName;

pub(crate) const UNKNOWN: &str = "this use of a thread local, which nothing shows to be alive";

const NOT_DECLARED: &str =
    "this use of the allocator or a thread local, which may be gone when the declared function is called. Its `total_if` can ask for it with `AreAlive`";

impl<'a> Builder<'a> {
    /// A proof that it is alive throughout the function, if that needs nothing of the author.
    pub(crate) fn alive_at_entry(&mut self, wanted: &FullName) -> Option<Expr<'a>> {
        let x = self.exprs;
        if statements::is_main(self.own.item().get()) {
            Some(x.call("alive_in_main", &[x.the("entry"), x.refl()]))
        } else if let Some(proof) = self.by_declared_order(wanted) {
            Some(proof)
        } else if !self.is_total() && self.destroyed.is_none() {
            Some(x.call("alive_if_partial", &[x.the("entry"), self.never_total()]))
        } else if self.own.item().get().is_linked() {
            self.by_tier(wanted)
        } else {
            None
        }
    }

    /// A proof that it is alive for this call.
    pub(crate) fn finds_alive(&mut self, wanted: &FullName) -> Result<Expr<'a>, Unsupported> {
        Ok(if let Some(proof) = self.alive_at_entry(wanted) {
            self.exprs.call("alive_for_calls", &[proof])
        } else if self.destroyed.is_none() && !self.own.summary().states_alive() {
            // Any other function's contract asks for what its body needs.
            if self.own.item().get().is_linked() {
                return self.unsupported(NOT_DECLARED);
            }
            return Err(self.flawed(Flaw::NoConstraint));
        } else if let Some(proof) = self.assume_alive(wanted) {
            proof
        } else {
            return self.unsupported(UNKNOWN);
        })
    }

    /// Tells the goals what is alive, if a callee's `total_if` asks.
    pub(crate) fn note_alive(&mut self) {
        let (x, summaries) = (self.exprs, self.plan.summaries());
        let is_asked = self.planned.uses().iter().any(|it| {
            summaries
                .find(it.id())
                .is_some_and(|callee| callee.reads_alive())
        });
        if !is_asked || self.is_async() {
            return;
        }

        let entry = self.begin_entry("alive");
        if statements::is_main(self.own.item().get()) {
            let alive = self.state.this_call.typed.field(x, "alive");
            let claim = Typed::apply(x, x.library("IsEverything"), &[alive]);
            let required = x.the("required");
            let proof = if self.does_io() {
                x.field(x.lowered(x.field(required, "0")), "2")
            } else {
                x.field(x.lowered(required), "1")
            };
            self.add_fact(entry, "", claim, proof);
        }
        for local in summaries.asked_by(self.own.item().id()) {
            if let Some(proof) = self.by_declared_order(local) {
                let claim = self.are_alive(&[self.import(&stage_of(local), &[])]);
                let name = format!("{}-{}", local.first(), name_of(local));
                self.add_fact(entry, &name, claim, x.field(proof, "it"));
            }
        }
    }

    fn are_alive(&self, stages: &[Expr<'a>]) -> Typed<'a> {
        let x = self.exprs;
        let claim = x.call("AreAlive", &[x.list(stages)]);
        Typed::apply(x, claim, &[self.state.this_call.typed])
    }

    // By the author

    /// `at_givens` fills in the two variables.
    fn assume_alive(&mut self, wanted: &FullName) -> Option<Expr<'a>> {
        let (x, stage) = (self.exprs, self.import(&stage_of(wanted), &[]));
        let assumed = self.calling.assumed.as_mut()?;
        if !assumed.contains(&stage) {
            assumed.push(stage);
        }
        let position = x.number(count(assumed.iter().position(|it| *it == stage)?));
        Some(x.call(
            "assumed_alive",
            &[x.the("outer"), x.the("stages"), position, x.refl()],
        ))
    }

    pub(super) fn assumed(&self) -> &[Expr<'a>] {
        match &self.calling.assumed {
            Some(stages) => stages.as_slice(),
            None => &[],
        }
    }

    pub(crate) fn check_assumed(&self, called: &Called<'a>) -> Result<(), Unsupported> {
        let callee = called.function.summary();
        let is_special = callee.has_starred || callee.has_io || callee.is_locking;
        if !self.assumed().is_empty() && (is_special || self.is_async() || self.binds_account()) {
            return self.unsupported(UNKNOWN);
        }
        Ok(())
    }

    /// A `CalleeMeaning`, with these givens in place of the function's own.
    pub(crate) fn at_givens(&self, meaning: Expr<'a>, givens: Expr<'a>) -> Expr<'a> {
        let (x, own) = (self.exprs, self.own_givens());
        if self.assumed().is_empty() {
            return replaced(x, meaning, &[(own, givens)]);
        }

        let stages = x.list(self.assumed());
        let supposing = x.call("supposing_alive", &[givens, stages]);
        let inside = substituted(
            x,
            replaced(x, meaning, &[(own, supposing)]),
            &[(x.the("outer"), givens), (x.the("stages"), stages)],
        );
        let inside = if self.keeps_numbers {
            inside
        } else {
            x.given(OTHER_GIVENS, supposing, inside)
        };
        x.call("assuming_alive", &[givens, stages, inside, x.refl()])
    }

    /// It goes under `total`, and asks the goal `NAME-alive`.
    pub(crate) fn and_alive(&mut self, name: &str, smaller: Expr<'a>) -> Expr<'a> {
        if self.assumed().is_empty() {
            return smaller;
        }
        let (x, stages) = (self.exprs, self.assumed().to_vec());
        let sides = [self.own_clause("total_if", None), self.are_alive(&stages)];
        let claim = Typed::apply(x, x.library("Entails"), &sides);
        let answer = self.ask(&format!("{name}-alive"), claim);

        let mut alive = x.apply(answer, &[x.the("total")]);
        if self.must_end() {
            let (owed, if_total) = (self.state.debts.model, x.function(&["total"], alive));
            let rule = x.call("alive_as_owed", &[self.own_givens(), x.list(&stages), owed]);
            alive = x.apply(rule, &[x.ends(), x.the("total"), if_total]);
        }
        x.pair(smaller, alive)
    }

    // By the declarations

    fn by_declared_order(&mut self, wanted: &FullName) -> Option<Expr<'a>> {
        let (x, mut alive) = (self.exprs, Vec::new());
        if let Some(destroyed) = self.destroyed {
            let rule = x.call("alive_at_exit", &[x.the("entry")]);
            self.add_used(destroyed, rule, x.refl(), &mut alive);
        } else {
            for local in self.plan.summaries().asked_by(self.own.item().id()) {
                let position = self.position_of_need(&Need::FindsAlive(local.clone()))?;
                alive.push((
                    local,
                    x.call("own_alive", &[x.the("entry"), position, x.refl()]),
                ));
            }
        }

        let mut next = 0usize;
        while let Some(&(local, proof)) = alive.get(next) {
            if local.id() == wanted.id() {
                return Some(proof);
            }
            self.add_used(local, x.library("alive_by_use"), proof, &mut alive);
            next = next.saturating_add(1);
        }
        None
    }

    /// What a linked function's body reaches has to be below something that its contract asks for.
    fn by_tier(&mut self, wanted: &FullName) -> Option<Expr<'a>> {
        let asked = self.plan.summaries().asked_by(self.own.item().id());
        let mut lower = used_below(self.plan.summaries(), &[wanted.clone()]);
        lower.push(wanted.clone());
        let user = asked.iter().find(|it| self.may_be_below(&lower, it))?;

        for it in lower.iter().chain(asked) {
            if it.is_of_linked() && self.plan.items().find(it.id()).is_none() {
                self.doubt = Some(NOT_DECLARED);
            }
        }
        let arguments = [
            self.import(&stage_of(wanted), &[]),
            self.import(&stage_of(user), &[]),
            self.import(&order_of(user, wanted), &[]),
            self.by_declared_order(user)?,
        ];
        Some(self.exprs.call("alive_by_use", &arguments))
    }

    /// Whether all of `lower` may outlast `upper`. The stage of another crate's private item isn't known here.
    fn may_be_below(&self, lower: &[FullName], upper: &FullName) -> bool {
        let items = self.plan.items();
        for it in lower {
            if let (Some(low), Some(high)) = (items.find(it.id()), items.find(upper.id()))
                && low.stage() >= high.stage()
            {
                return false;
            }
        }
        !lower.contains(upper)
    }

    fn add_used(
        &self,
        user: &FullName,
        rule: Expr<'a>,
        proof: Expr<'a>,
        alive: &mut Vec<(&'a FullName, Expr<'a>)>,
    ) {
        let x = self.exprs;
        for used in self.plan.summaries().used_by(user.id()) {
            if !alive.iter().any(|(local, _)| local.id() == used.id()) {
                let arguments = [
                    self.import(&stage_of(used), &[]),
                    self.import(&stage_of(user), &[]),
                    self.import(&use_of(user, used), &[]),
                    proof,
                ];
                alive.push((used, x.apply(rule, &arguments)));
            }
        }
    }
}
