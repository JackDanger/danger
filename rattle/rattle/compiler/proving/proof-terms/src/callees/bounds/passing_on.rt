// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Passing on one of the function's own bounds.
//!
//! One whose types have no lifetimes holds for some lifetime that outlasts the call. That has a key, which each
//! region that stays in the call includes.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::relaxed::{Span, says_it_lasts};
use crate::items::Member;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use base::ItemPath;
use statements::{Constraint, Sort, Terms, all_constraints, constraints_of};
use types::{Head, ItemRef, KindRef, Lifetime};

pub(crate) const KEPT_TOO_LONG: &str =
    "passing on a bound that may be kept for longer than its type is known to live; add a bound like `T: 'static`, where `T` is a type parameter";

impl<'a> Builder<'a> {
    /// Whether it has a bound for no lifetime that its header names, and something that could keep one.
    pub(crate) fn may_pass_on_a_bound(&self) -> bool {
        let mut terms = self.terms();
        for constraint in &self.tried(constraints_of(&mut terms)).unwrap_or(Vec::new()) {
            if matches!(constraint, Constraint::TypeLives(_, None))
                || self.subject_of(&mut terms, constraint).is_some()
                    && self.declared_span(&mut terms, constraint).is_none()
            {
                return self.may_keep_a_bound();
            }
        }
        false
    }

    fn may_keep_a_bound(&self) -> bool {
        let table = self.function.table();
        for ty in table.all() {
            if table.head(ty) == Head::Dyn {
                return true;
            }
        }
        for it in self.planned.uses() {
            if let goals::Use::Calls(id, ..) = *it
                && let Some(callee) = self.own.item().items().find(id)
                && self.has_lives(callee)
            {
                return true;
            }
        }
        false
    }

    pub(crate) fn own_span(
        &mut self,
        terms: &mut Terms<'a>,
        constraint: &Constraint<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        match &self.declared_span(terms, constraint) {
            Some(all) => Ok(Some(self.span_at(terms, all, None)?)),
            None => Ok(None),
        }
    }

    /// One of the function's own constraints.
    pub(crate) fn show_own(
        &mut self,
        position: Expr<'a>,
        constraint: &Constraint<'a>,
        span: Span<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        if !matches!(
            constraint,
            Constraint::LastsTheCall(_) | Constraint::TypeLives(..)
        ) {
            self.rule_out_debts();
        }
        if let Some(shown) = self.show_promised(position, constraint, span)? {
            return Ok(shown);
        }
        let rules = ["own_now", "own_always", "own_meanwhile", "relaxed_own"];
        self.pass_on_by(rules, position, constraint, span)
    }

    /// Whether the next function restates what the function's own constraint says of this method.
    pub(crate) fn is_restated(&self, witness: &Type<'a>, member: Member<'a>) -> bool {
        member.declared.is_supplied() && self.is_of_hidden_type(witness)
    }

    /// A method that the library supplies always ends and does nothing. A `dyn` says that it ends only by its tag, which
    /// adds that it never panics.
    pub(crate) fn plain_when_opened(
        &self,
        member: Member<'a>,
        promised: Expr<'a>,
        shown: Expr<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        let (strong, allowed, shown) = if self.is_total() {
            (promised, x.library("calm_does_nothing"), shown)
        } else {
            let ends = [promised, x.unit(), self.never_total(), x.refl(), shown];
            let rules = ItemPath::root("RattleChecker").child("Generics");
            (
                x.apply(x.global(&rules.child("PlainOpened"), "ending"), &[promised]),
                self.nothing_done(),
                x.call("ending_if_partial", &ends),
            )
        };
        // `Drop`'s promise may be about another `Self`, and neither shows anything.
        let ensured = if member.declared.is_drop_test() {
            x.library("shows_nothing")
        } else {
            x.the("ensured")
        };
        let follows = x.value(&[
            ("requires", x.the("required")),
            ("ensures", x.function(&["returned", "ensured"], ensured)),
            ("is_total", x.function(&["ends"], x.the("ends"))),
            ("allowed", allowed),
        ]);
        x.call(
            "promising_less",
            &[
                strong,
                x.refl(),
                x.unit(),
                x.function(&["ghost"], x.the("ghost")),
                x.refl(),
                x.function(&["ghost", "this", "passed", "required"], follows),
                shown,
            ],
        )
    }

    /// The same as `show_own`, for a function in the caller's cycle.
    pub(crate) fn own_in_cycle(
        &mut self,
        position: Expr<'a>,
        constraint: &Constraint<'a>,
        span: Span<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let mut terms = self.terms();
        if self.openings.current().is_some()
            && span != Span::TheCall
            && self.own_span(&mut terms, constraint)?.is_none()
        {
            return self.unsupported(
                "total recursion through a lasting bound while a `dyn` is open",
            );
        }

        let rules = [
            "own_now_in_cycle",
            "own_always_in_cycle",
            "own_meanwhile_in_cycle",
            "own_in_cycle",
        ];
        self.pass_on_by(rules, position, constraint, span)
    }

    fn pass_on_by(
        &mut self,
        rules: [&'static str; 4],
        position: Expr<'a>,
        constraint: &Constraint<'a>,
        span: Span<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let [now, always, meanwhile, throughout] = rules;
        let (x, mut terms) = (self.exprs, self.own_scope.clone());
        let constraints = self.stated(all_constraints(&mut terms, self.plan.summaries()))?;

        match (self.own_span(&mut terms, constraint)?, span) {
            (None, Span::TheCall) => Ok(x.call(now, &[position, x.refl(), x.refl(), x.refl()])),
            (Some(own), _) if own == x.list(&[]) => Ok(x.call(
                always,
                &[position, x.refl(), x.refl()],
            )),
            (Some(own), Span::TheCall) => {
                let (parts, mut proofs) = (self.parts_in(own), Vec::new());
                for part in &parts {
                    let Some(lasts) = constraints
                        .iter()
                        .position(|it| says_it_lasts(it, part.region))
                    else {
                        return self.unsupported(
                            "a bound that holds for a lifetime which a drop ignores",
                        );
                    };
                    proofs.push(x.call(
                        "own_lasts",
                        &[
                            self.own_givens(),
                            part.term,
                            x.number(count(lasts)),
                            x.refl(),
                        ],
                    ));
                }
                let lasts = self.by_parts(&parts, proofs, "within_both", &[]).1;
                Ok(x.call(meanwhile, &[position, x.refl(), x.refl(), lasts]))
            }
            (Some(own), Span::Throughout(shorter)) => Ok(x.call(
                throughout,
                &[position, x.refl(), self.span_bound(shorter, own)?],
            )),
            (None, Span::Throughout(shorter)) => {
                let Ok(within) = self.span_bound(shorter, self.bounds_lifetime()) else {
                    return self.unsupported(KEPT_TOO_LONG);
                };
                Ok(self.outside_openings(x.call(throughout, &[position, x.refl(), within])))
            }
        }
    }

    /// Lets a proof for a named lifetime use the function's bounds as they are before any `dyn` is opened.
    pub(crate) fn outside_openings(&self, shown: Expr<'a>) -> Expr<'a> {
        if self.openings.current().is_none() {
            return shown;
        }
        let x = self.exprs;
        x.call("shown_outside", &[self.givens_within(&[]), shown, x.refl()])
    }

    /// How many keys last the call, besides the lifetime parameters'.
    pub(crate) fn unnamed_key_count(&self) -> usize {
        self.hidden_slots
            .len()
            .saturating_add(self.has_bounds_key as usize)
    }

    /// Only the keys of the lifetimes that may have ended come between it and the loans'.
    pub(crate) fn bounds_key(&self) -> u32 {
        self.first_local_key()
            .saturating_sub(count(self.dangling_parameters().len()))
            .saturating_sub(1)
    }

    fn has_lives(&self, callee: ItemRef<'a>) -> bool {
        let KindRef::Function(function) = callee.kind() else {
            return false;
        };
        let is_written = callee
            .lasting_types()
            .iter()
            .any(|it| it.1 != Lifetime::Static);
        if function.outliving_in_call().is_empty()
            && function.outliving_in_witness().is_empty()
            && function.outliving_parameters().is_empty()
        {
            return is_written;
        }
        is_written
            || matches!(&Terms::new(callee), Ok(it) if it.scope.slots().iter().any(|slot| slot.sort == Sort::HiddenLifetime))
    }
}
