// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls within a cycle, which have to be at smaller arguments by the author's `NAME-size`.
//!
//! A generic callee that is given an impl from the cycle gets it as total only below a limit. Its own
//! `total_if` then says which arguments have to be smaller. A subtrait's members are typed over its
//! supertrait's, so they are made again too.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::relaxed::Span;
use crate::callees::showing::Goal;
use crate::items::Callable;
use crate::ownership::values::Typed;
use crate::terms::expr::{Braces, Expr, Exprs, Node};
use crate::terms::instances::Type;
use crate::terms::rewrite::Rewrite;
use goals::{Library, Planned};
use statements::{Scope, Selection, Sort};
use types::Head;

pub(crate) const ANOTHER_IMPL: &str =
    "a total recursive call that is given an impl other than the caller's own bounds";

/// The term has no binders.
pub(crate) fn replaced<'a>(
    x: &'a Exprs,
    expr: Expr<'a>,
    pairs: &[(Expr<'a>, Expr<'a>)],
) -> Expr<'a> {
    if pairs.is_empty() {
        return expr;
    }
    let mut rewrite = Rewrite::of(x, expr);
    while let Some(part) = rewrite.next() {
        match (pairs.iter().find(|it| it.0 == part), x.node(part)) {
            (Some(pair), _) => rewrite.put(pair.1),
            (None, Node::Apply(..) | Node::Record(..)) => rewrite.enter(),
            _ => rewrite.put(part),
        }
    }
    rewrite.result()
}

/// How a function reaches one that it calls.
#[derive(Clone, Copy)]
pub(crate) enum Reached<'a> {
    Partial,
    Lower,
    /// With the callee's plan.
    Cycle(&'a Planned),
}

impl Reached<'_> {
    pub(crate) fn is_lower(self) -> bool {
        matches!(self, Reached::Lower)
    }
}

impl<'a> Builder<'a> {
    pub(crate) fn is_in_cycle(&self, called: &Called<'a>) -> bool {
        matches!(self.reach_of(called.function), Ok(Reached::Cycle(_)))
    }

    /// Its `CalleeMeaning`.
    pub(crate) fn callee_in_cycle(
        &mut self,
        called: &Called<'a>,
        planned: &Planned,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut each) = (self.exprs, Vec::new());
        let generics = self.offered_generics(called.function, self.generics_of(called));
        for goal in self.needs_in_cycle(called, Span::TheCall)? {
            each.push(self.show_goal(goal)?);
        }
        let shown = self.at_bound_lifetimes(self.all_in_cycle(&each));
        self.place_hidden_bounds(called)?;

        Ok(x.call(
            "callee_in_cycle",
            &[
                self.own_givens(),
                self.offered_index(called.function),
                self.offered_contract(called.function),
                self.offered_size(called.function, planned),
                x.function(&["regions"], self.at_bound_lifetimes(generics)),
                self.picked(called),
                self.positions(called),
                self.fixed_lifetimes(),
                x.list(&self.calling.described.bounds),
                x.function(&["regions", "during", "lasts", "outlive"], shown),
                self.is_offered(called.function),
                self.may_roam(called.function),
            ],
        ))
    }

    /// The callee's bounds have to take the same lifetimes as the caller's.
    pub(crate) fn needs_in_cycle(
        &mut self,
        called: &Called<'a>,
        span: Span<'a>,
    ) -> Result<Vec<Goal<'a>>, Unsupported> {
        if self.ranked_needs(called)?.iter().any(|it| it.is_some()) {
            return self.unsupported(ANOTHER_IMPL);
        }

        let mut goals = Vec::new();
        for (need, its_span, lifetimes) in self.needs_and_spans(called, span)? {
            if lifetimes > 0 && self.position_of_need(&need).is_none() {
                return self.unsupported(ANOTHER_IMPL);
            }
            goals.push(Goal::InCycle(need, its_span));
        }
        Ok(goals)
    }

    pub(crate) fn all_in_cycle(&self, each: &[Expr<'a>]) -> Expr<'a> {
        let mut shown = self.exprs.library("none_in_cycle");
        for one in each.iter().rev() {
            shown = self.exprs.call("and_in_cycle", &[*one, shown]);
        }
        shown
    }

    /// The `Size` of the contract that this proof uses, or proves.
    pub(crate) fn offered_size(&self, function: Callable<'a>, planned: &Planned) -> Expr<'a> {
        let part = if self.calls_with_io(function) {
            "io-size"
        } else {
            "size"
        };
        self.at_levels_of(function, planned.cite(Library::Goals, part))
    }

    fn size_of(&self, called: &Called<'a>, planned: &Planned, values: &[Typed<'a>]) -> Typed<'a> {
        let x = self.exprs;
        let Ok(slots) = self.passed_for(called.function, &[], &called.arguments, Selection::Plain)
        else {
            return Typed::fixed(self.unstated());
        };

        let written = planned.cite(Library::Invariants, "size");
        let mut size = self.at_levels_of(called.function, written);
        for (_, argument) in &slots {
            size = x.apply(size, &[*argument]);
        }
        Typed::apply(x, size, values)
    }

    fn own_size(&self) -> Typed<'a> {
        let (own, mut values) = (self.itself(), Vec::new());
        for it in &self.state.parameters {
            values.push(it.original.typed);
        }
        self.size_of(&own, self.own_planned(), &values)
    }

    pub(crate) fn ask_smaller(
        &mut self,
        called: &Called<'a>,
        planned: &Planned,
        name: &str,
        values: &[Typed<'a>],
    ) -> Expr<'a> {
        let (x, sizes) = (
            self.exprs,
            [self.size_of(called, planned, values), self.own_size()],
        );
        let less = Typed::apply(x, x.library("NaturalLess"), &sizes);
        self.ask_if_total(&format!("{name}-smaller"), less)
    }

    /// It may assume the function's own `total_if`, which is `total`, unless a lock may be held.
    pub(crate) fn ask_if_total(&mut self, name: &str, claim: Typed<'a>) -> Expr<'a> {
        if let Some(why) = self.resources.lock_tables.why {
            return self.ask_if_ending(name, claim, why);
        }
        if self.must_end() {
            return self.ask(name, claim);
        }

        let (x, sides) = (self.exprs, [self.own_clause("total_if", None), claim]);
        x.apply(
            self.ask(name, Typed::apply(x, x.library("Entails"), &sides)),
            &[x.the("total")],
        )
    }

    // Impls in the cycle

    /// The callee's `total_if`, at any limit that the caller's own size is within.
    pub(crate) fn ask_ends(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
    ) -> Expr<'a> {
        let (x, name, claim) = (
            self.exprs,
            format!("{name}-ends"),
            self.clause(called.function, "total_if", &called.arguments, values),
        );
        let pairs = self.limited_impls(&called.arguments, x.the("limit"));
        if pairs.is_empty() {
            return self.ask_total_if(called, &name, claim);
        }

        let limited = Typed {
            term: x.function(&["limit"], replaced(x, claim.term, &pairs)),
            path: x.function(&["limit"], replaced(x, claim.path, &pairs)),
        };
        let claim = Typed::apply(x, x.library("AtAnyLimit"), &[self.own_size(), limited]);
        x.apply(
            self.ask_total_if(called, &name, claim),
            &[self.size_limit(), x.the("within")],
        )
    }

    fn ask_total_if(&mut self, called: &Called<'a>, name: &str, claim: Typed<'a>) -> Expr<'a> {
        self.asked.advice = self.lock_limit_text(called.function);
        let answer = self.ask_if_total(name, claim);
        self.asked.advice = String::new();
        answer
    }

    /// The callee's `Generics`.
    pub(crate) fn limited_generics(&mut self, called: &Called<'a>) -> Expr<'a> {
        let pairs = self.limited_impls(&called.arguments, self.size_limit());
        replaced(self.exprs, self.generics_of(called), &pairs)
    }

    fn size_limit(&self) -> Expr<'a> {
        let x = self.exprs;
        x.field(x.field(x.the("entry"), "budget"), "size")
    }

    /// Each one's members, and what replaces them.
    fn limited_impls(
        &mut self,
        arguments: &[Type<'a>],
        limit: Expr<'a>,
    ) -> Vec<(Expr<'a>, Expr<'a>)> {
        let mut pairs = Vec::new();
        if !self.planned.is_recursive() {
            return pairs;
        }

        for (witness, below) in self.impls_in(arguments).iter().rev() {
            if let Some(pair) = self.limited_members(witness, below, &pairs, limit) {
                pairs.push(pair);
            }
        }
        pairs
    }

    /// Each with its `members_below`. It comes before those, and before the impls that meet its own bounds.
    fn impls_in(&mut self, arguments: &[Type<'a>]) -> Vec<(Type<'a>, Vec<Type<'a>>)> {
        let (mut all, mut pending) = (Vec::new(), arguments.to_vec());
        let most = self.plan.items().limits().max_type_size() as usize;
        while let Some(ty) = pending.pop() {
            pending.append(&mut ty.parts.clone());
            if matches!(ty.head, Head::Impl(_) | Head::BuiltIn(_)) {
                let below = self.members_below(&ty).unwrap_or_default();
                // An associated type's bound may lead to ever larger impls.
                if all.len() < most {
                    pending.append(&mut below.clone());
                }
                all.push((ty, below));
            }
        }
        all
    }

    /// The other witnesses whose members the type of this one's takes, such as its supertraits'.
    fn members_below(&mut self, witness: &Type<'a>) -> Option<Vec<Type<'a>>> {
        let (own, mut below) = (self.itself(), Vec::new());
        let (mut terms, value, variables) = self.in_own_scope(witness).ok()?;
        let (of, at) = self.tried(terms.scope.bound_of(&value))?;
        let scope = self.tried(Scope::new(of.item()))?;
        for slot in scope.slots() {
            if slot.sort == Sort::Members
                && !slot.path.is_empty()
                && let Some(other) = &self.tried(terms.scope.follow(&slot.path, &at))
                && !other.is(&value)
            {
                let ty = self.translate(&mut terms, other, &own, &variables);
                below.push(self.normalized(&ty));
            }
        }
        Some(below)
    }

    fn is_any_replaced(&self, witnesses: &[Type<'a>], pairs: &[(Expr<'a>, Expr<'a>)]) -> bool {
        for (replaced, _) in pairs {
            for witness in witnesses {
                if self.members(witness) == *replaced {
                    return true;
                }
            }
        }
        false
    }

    /// `inner` has those that are replaced so far.
    fn limited_members(
        &mut self,
        witness: &Type<'a>,
        below: &[Type<'a>],
        inner: &[(Expr<'a>, Expr<'a>)],
        limit: Expr<'a>,
    ) -> Option<(Expr<'a>, Expr<'a>)> {
        let (x, methods) = (self.exprs, self.methods_of(witness)?);
        let (mut terms, value, variables) = self.in_own_scope(witness).ok()?;
        if self.stated(terms.is_marker(&value)).ok()? || terms.scope.is_family(&value) {
            return None;
        }
        let whole = self.import(&self.tried(terms.members(&value))?, &variables);
        let members = replaced(x, whole, inner);

        let (mut fields, mut is_limited) = (Vec::new(), self.is_any_replaced(below, inner));
        let of = self.tried(terms.scope.bound_of(&value))?.0;
        for member in &self.summary_of(of).ok()?.ghosts {
            fields.push((
                x.common(member.name.as_str()),
                x.field(members, member.name.as_str()),
            ));
        }
        for method in &methods {
            let name = method.function.seen.item().name();
            let (ends, allows) = (format!("{name}-total_if"), format!("{name}-allows"));
            let clause = x.field(members, &ends);

            is_limited = is_limited || self.is_in_cycle(method);
            fields.push((
                x.common(&ends),
                if let Ok(Reached::Cycle(planned)) = self.reach_of(method.function) {
                    self.below_limit(method, planned, clause, limit)
                } else {
                    clause
                },
            ));
            fields.push((x.common(&allows), x.field(members, &allows)));
        }
        for method in &statements::markable_methods(of) {
            for keyword in ["total_if", "allows"] {
                let name = format!("{}-{keyword}", method.item().name());
                fields.push((x.common(&name), x.field(members, &name)));
            }
        }
        fields.push((x.common("is-large"), x.field(members, "is-large")));

        if is_limited && !inner.iter().any(|it| it.0 == whole) {
            Some((whole, x.record(Braces::Value, &fields)))
        } else {
            None
        }
    }

    fn below_limit(
        &self,
        method: &Called<'a>,
        planned: &Planned,
        clause: Expr<'a>,
        limit: Expr<'a>,
    ) -> Expr<'a> {
        let (x, mut binders, mut values) = (self.exprs, Vec::new(), Vec::new());
        for index in 0..self.arity(method.function) {
            let binder = x.common(&format!("argument-{index}"));
            binders.push(binder);
            values.push(Typed::fixed(x.bound(binder)));
        }

        let as_written = Typed::apply(x, x.apply(clause, &[x.the("inner-call")]), &values).term;
        let mut limited = x.call(
            "Besides",
            &[
                as_written,
                x.call(
                    "NaturalLess",
                    &[self.size_of(method, planned, &values).term, limit],
                ),
            ],
        );
        while let Some(binder) = binders.pop() {
            limited = x.lambda(binder, limited);
        }
        x.function(&["inner-call"], limited)
    }
}
