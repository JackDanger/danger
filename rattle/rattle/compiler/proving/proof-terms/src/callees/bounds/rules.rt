// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound whose type is `OnAccount`, so that its methods may have a triple on the thread's account.

use super::Need;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::higher_ranked::Ranked;
use crate::callees::relaxed::Span;
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::items::{Callable, Member};
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use statements::{Constraint, Sort, Terms};

const PLAIN_BOUND: &str =
    "a closure whose spec binds the thread's account, unless it is passed as `OnAccount`";

const OTHER_LIFETIMES: &str =
    "a triple on the thread's account, for a bound with other lifetimes than its own";

fn has_rules(terms: &Terms<'_>) -> bool {
    terms.scope.slots().iter().any(|it| it.sort == Sort::Rule)
}

impl<'a> Builder<'a> {
    /// `terms` is the scope that the constraint is from.
    pub(crate) fn asks_rule(&self, terms: &mut Terms<'a>, constraint: &Constraint<'a>) -> bool {
        let Constraint::Method(witness, index, _) = constraint else {
            return false;
        };
        if !has_rules(terms) {
            return false;
        }
        matches!(&self.tried(terms.own_rule(witness, *index)), Some(Some(_)))
    }

    fn own_with_rule(&mut self, need: &Need<'a>) -> Option<(Expr<'a>, Constraint<'a>)> {
        if !has_rules(&self.own_scope) {
            return None;
        }
        let (found, mut terms) = (self.own_constraint(need)?, self.own_scope.clone());
        if self.asks_rule(&mut terms, &found.1) {
            Some(found)
        } else {
            None
        }
    }

    /// The function's own bound may not have the plain triples.
    pub(crate) fn check_no_rule(&mut self, need: &Need<'a>) -> Result<(), Unsupported> {
        if self.own_with_rule(need).is_some() {
            return self.unsupported(
                "a method of a type that is `OnAccount`, unless it is passed on as one",
            );
        }
        Ok(())
    }

    pub(crate) fn check_is_plain(&self, method: Callable<'a>) -> Result<(), Unsupported> {
        if method.summary().binds_account() {
            return self.unsupported(PLAIN_BOUND);
        }
        Ok(())
    }

    pub(crate) fn show_by_rule(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        ranked: &Option<Ranked<'a>>,
        span: Span<'a>,
    ) -> Showing<'a> {
        let (x, need) = (self.exprs, Need::Method(witness.clone(), member));
        if let Some((position, constraint)) = &self.own_with_rule(&need) {
            if ranked.is_some() {
                return self.unsupported(OTHER_LIFETIMES);
            }
            return Ok(Next::Shown(self.show_own(*position, constraint, span)?));
        }

        let Some(method) = self.method_of(witness, member) else {
            return Ok(self.with_no_rule(witness, member, ranked, span));
        };
        if !method.function.summary().binds_account() {
            return Ok(self.with_no_rule(witness, member, ranked, span));
        }

        let (given, own) = (
            self.assumed_by_bound(witness, member)?,
            self.assumed_by_code(witness, member)?,
        );
        if ranked.is_some()
            || self.by_implied(member, &given, &own)?.is_some()
            || self.narrowing(&method, member)?.is_some()
        {
            return self.unsupported(OTHER_LIFETIMES);
        }
        if !self.reach_of(method.function)?.is_lower() {
            return self.unsupported(
                "a cycle of calls through a function whose spec binds the thread's account",
            );
        }

        self.check_unconditional(&method)?;
        let parts = [
            self.changing_contract(method.function),
            self.limited_generics(&method),
            x.refl(),
            x.refl(),
            self.is_offered(method.function),
            self.may_roam(method.function),
        ];
        let rule = x.call("relaxed_changing", &parts);
        Ok(Next::After(vec![Goal::All(method, Some(span))], Then::Apply(rule)))
    }

    fn with_no_rule(
        &self,
        witness: &Type<'a>,
        member: Member<'a>,
        ranked: &Option<Ranked<'a>>,
        span: Span<'a>,
    ) -> Next<'a> {
        let goal = match ranked {
            Some(it) => Goal::Ranked(it.clone(), span),
            None => Goal::Method(witness.clone(), member, span),
        };
        Next::After(vec![goal], Then::Apply(self.exprs.library("with_no_rule")))
    }
}
