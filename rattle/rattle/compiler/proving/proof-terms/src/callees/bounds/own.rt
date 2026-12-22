// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The function's own constraints as the logic's `Kept`, by definitions that the crate's functions share.
//! The logic's rules for them leave antt many arguments to find, and it writes each constraint out.

use crate::Role;
use crate::builder::Builder;
use crate::terms::expr::{Expr, Node};

const METHOD: &str = "crate-own-method";

const FACT: &str = "crate-own-fact";

/// That `'static` lasts any call.
const FOREVER: &str = "crate-own-forever";

/// The logic's `triples_if_partial`, with the givens as an argument.
const TRIPLES: &str = "crate-own-triples";

const RELAXED: &str = "RattleTyping.Relaxed";

impl<'a> Builder<'a> {
    /// The logic's `Evidence` in place of such a rule.
    pub(super) fn own_evidence(&self, proof: Expr<'a>) -> Option<Expr<'a>> {
        if !self.shows_from_own_givens() {
            return None;
        }
        let x = self.exprs;
        let (rule, arguments) = x.spine(proof);
        let always = x.library("within_static");
        if rule == x.library("lasts_always") || rule == x.library("lasts_forever") {
            let kept = x.global(&self.modules.needs, FOREVER);
            return Some(self.by_shared_kept(x.apply(kept, &[self.own_givens()]), always));
        }
        let (is_fact, position, ends) = match *arguments.as_slice() {
            [own, _] if rule == x.library("relaxed_fact") => (
                true,
                x.split(own, "own_constraint")?.0,
                always,
            ),
            [position, _] if rule == x.library("own_constraint") && self.is_own_fact(position) => (
                true, position, always,
            ),
            [position, _, _] if rule == x.library("own_always") => (false, position, always),
            [position, _, within] if rule == x.library("relaxed_own") => (false, position, within),
            [position, ..] if rule == x.library("own_now") => (false, position, self.in_call()?),
            [position, _, _, lasts] if rule == x.library("own_meanwhile") => {
                let within = x.call("within_in_turn", &[self.in_call()?, lasts]);
                (false, position, within)
            }
            _ => return None,
        };
        if !matches!(x.node(position), Node::Number(_)) {
            return None;
        }

        let (givens, same) = (self.own_givens(), self.identity());
        let kept = if is_fact {
            x.apply(
                x.global(&self.modules.needs, FACT),
                &[givens, position, same, same],
            )
        } else {
            x.apply(x.global(&self.modules.needs, METHOD), &[givens, position])
        };
        Some(self.by_shared_kept(kept, ends))
    }

    pub(crate) fn by_own_evidence(&self, shown: &[Expr<'a>]) -> Vec<Expr<'a>> {
        let mut all = Vec::new();
        for proof in shown {
            all.push(match self.own_evidence(*proof) {
                Some(evidence) => self.by_evidence(evidence),
                None => *proof,
            });
        }
        all
    }

    /// Locks, futures, accessors and calls that assume what is alive have others.
    fn shows_from_own_givens(&self) -> bool {
        let x = self.exprs;
        !self.keeps_numbers
            && self.future.is_none()
            && self.destroyed.is_none()
            && self.assumed().is_empty()
            && !self.own.summary().states_alive()
            && self.own_givens() == x.call("givens", &[x.the("entry")])
    }

    fn by_shared_kept(&self, kept: Expr<'a>, ends: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        self.reused.cites_own.set(true);
        x.call("from_kept", &[kept, x.number(0), self.identity(), ends])
    }

    pub(crate) fn triples_if_partial(&self) -> Expr<'a> {
        let x = self.exprs;
        if !self.has_one_entry() {
            return x.library("triples_if_partial");
        }
        self.reused.cites_own.set(true);
        x.apply(x.global(&self.modules.needs, TRIPLES), &[self.own_givens()])
    }

    fn declare_triples(&mut self) {
        let x = self.exprs;
        let (givens, function) = (x.the("givens"), x.the("function"));
        let impls = "RattleChecker.Generics.GenericImpls";
        let wanted = self.logic("RattleTyping.Givens", "IsWantedTotal", &[givens]);
        let used = self.logic("RattleStatements.Use", "calls_partially", &[function]);
        let used = self.logic("RattleTyping.Givens", "Calls", &[givens, used]);
        let ty = x.arrow(
            used,
            self.logic(impls, "HasTriplesIfMet", &[givens, function]),
        );
        let ty = x.arrow(x.arrow(wanted, x.library("Empty")), ty);
        let ty = x.arrow(
            self.logic("RattleStatements.Goal", "MayRoam", &[function]),
            ty,
        );
        let contract = self.logic("RattleDescriptions.Function", "FunctionContract", &[]);
        let ty = x.pi(x.common("function"), contract, ty);
        let ty = x.pi(x.common("givens"), x.library("Givens"), ty);
        let body = x.function(&["givens"], x.library("triples_if_partial"));
        self.declare_shared(TRIPLES, Role::Lemma, self.in_any_setting(ty), body);
    }

    fn is_own_fact(&self, position: Expr<'a>) -> bool {
        self.reused.own_facts.contains(&position)
    }

    /// That a call ends while the function's bounds hold.
    fn in_call(&self) -> Option<Expr<'a>> {
        let sides = [self.exprs.the("during"), self.bounds_lifetime()];
        let proof = self.logic("RattleTypes.Lifetime", "meet_right", &sides);
        self.reused.is_for_a_call.then_some(proof)
    }

    pub(crate) fn declare_own_constraints(&mut self) {
        if !self.reused.cites_own.get() {
            return;
        }
        self.declare_triples();
        let x = self.exprs;
        let (givens, position) = (x.the("givens"), x.the("position"));
        let all = [x.field(givens, "constraints"), position];
        let own = self.logic("RattleTyping.Givens", "constraint_at", &all);
        let during = x.field(x.field(x.field(givens, "budget"), "witnesses"), "during");
        let kept = self.logic("RattleChecker.Generics.Evidence", "Kept", &[givens]);

        let span = self.logic(RELAXED, "during_in", &[own, during]);
        let lasts = x.call("within_itself", &[span]);
        let how = self.logic("RattleDescriptions.Mode", "throughout", &[during]);
        let shown = x.call("relaxed_own", &[position, x.refl(), lasts]);
        self.declare_own(METHOD, kept, self.kept_relaxed(how, own, shown));

        let (bare, same) = (
            self.logic(RELAXED, "unrelaxed", &[own]),
            "RattleChecker.Generics.GenericImpls",
        );
        let sides = [self.logic(RELAXED, "is_a_fact", &[bare]), x.truth(true)];
        let is_fact = self.logic(same, "AreSame", &sides);
        let is_bare = self.logic(same, "AreSame", &[own, bare]);
        let holds = |name| x.apply(x.the(name), &[x.refl()]);
        let inner = x.call("own_constraint", &[position, holds("is-bare")]);
        let shown = x.call("relaxed_fact", &[inner, holds("is-fact")]);
        let how = self.logic("RattleDescriptions.Mode", "at_any_time", &[]);
        let body = x.function(&["is-fact", "is-bare"], self.kept_relaxed(how, own, shown));
        self.declare_own(FACT, x.arrow(is_fact, x.arrow(is_bare, kept)), body);

        let lasts = self.logic(
            "RattleDescriptions.Function",
            "lasts_the_call",
            &[x.list(&[])],
        );
        let body = self.kept_relaxed(how, lasts, x.call("lasts_always", &[x.refl()]));
        let ty = x.pi(x.common("givens"), x.library("Givens"), kept);
        let body = x.function(&["givens"], body);
        self.declare_shared(FOREVER, Role::Abbreviation, self.in_any_setting(ty), body);
    }

    fn kept_relaxed(&self, how: Expr<'a>, own: Expr<'a>, shown: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let relaxed = self.logic("RattleDescriptions.Function", "relaxed", &[how, own]);
        x.value(&[
            ("during", x.list(&[])),
            ("constraints", x.list(&[relaxed])),
            ("shown", shown),
        ])
    }

    fn declare_own(&mut self, name: &str, ty: Expr<'a>, body: Expr<'a>) {
        let x = self.exprs;
        let ty = x.pi(x.common("position"), x.library("Natural"), ty);
        let ty = x.pi(x.common("givens"), x.library("Givens"), ty);
        let body = x.function(&["givens", "position"], body);
        self.declare_shared(name, Role::Abbreviation, self.in_any_setting(ty), body);
    }
}
