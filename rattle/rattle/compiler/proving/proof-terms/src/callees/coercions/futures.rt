// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The future that a `dyn`'s method returns. A coercion promises its methods, and a caller boxes it.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Need;
use crate::callees::relaxed::Span;
use crate::callees::showing::Goal;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::{Instance, Outline, Type};
use crate::terms::refusals::Flaw;
use statements::Constraint;
use types::{Awaited, BoundRef, FAMILY_TYPE, Head, HeadRef, Level};

/// `Future`'s part after `Self`.
const OUTPUT: u32 = 1;

const UNBOXED: &str = "using the future of a `dyn`'s method without making it a `dyn Future`";

/// An impl's, at some lifetimes.
#[derive(Drop)]
struct Returned<'a> {
    family: Type<'a>,
    bounds: Type<'a>,
    ty: Type<'a>,
    drop: Type<'a>,
    future: Type<'a>,
}

impl<'a> Builder<'a> {
    // The coercion

    fn returned_at(
        &mut self,
        witness: &Type<'a>,
        it: Awaited<'a>,
        lifetimes: &[Expr<'a>],
    ) -> Returned<'a> {
        let family = self.normalized(&Instance::applied(
            witness,
            it.family.index(),
            lifetimes,
            &[],
        ));
        let bounds = self.normalized(&Instance::applied(
            witness,
            it.bounds.index(),
            lifetimes,
            &[],
        ));
        let ty = self.resolved_part(&family, FAMILY_TYPE);
        let (drop, future) = (
            self.resolved_part(&bounds, it.drop.0),
            self.resolved_part(&bounds, it.future.0),
        );
        Returned {
            drop: self.fitted(&drop, &[ty.clone()]),
            future: self.fitted(&future, &[ty.clone()]),
            family,
            bounds,
            ty,
        }
    }

    fn returned_forever(&mut self, witness: &Type<'a>, it: Awaited<'a>) -> Returned<'a> {
        self.returned_at(
            witness,
            it,
            &vec![self.exprs.list(&[]); it.family.lifetime_count()],
        )
    }

    fn lifetimes_awaited(&self, it: Awaited<'a>) -> Vec<Expr<'a>> {
        let mut lifetimes = Vec::new();
        for index in 0..count(it.family.lifetime_count()) {
            lifetimes.push(self.argument_lifetime(index));
        }
        lifetimes
    }

    /// A function of those.
    fn for_any_call(&self, it: Awaited<'a>, term: Expr<'a>) -> Expr<'a> {
        self.exprs.function(
            &["more"],
            self.with_more_lifetimes(count(it.family.lifetime_count()), term),
        )
    }

    /// The logic's numbered witnesses.
    pub(super) fn future_witnesses(
        &mut self,
        witness: &Type<'a>,
        it: Awaited<'a>,
    ) -> [Expr<'a>; 4] {
        let own = self.returned_forever(witness, it);
        [
            self.concrete(&own.family),
            self.concrete(&own.bounds),
            self.concrete(&own.drop),
            self.concrete(&own.future),
        ]
    }

    pub(super) fn future_name(&mut self, witness: &Type<'a>, it: Awaited<'a>) -> Expr<'a> {
        let (x, own) = (
            self.exprs,
            self.returned_at(witness, it, &self.lifetimes_awaited(it)),
        );
        x.call(
            "future_name",
            &[
                x.number(count(it.family.lifetime_count())),
                self.for_any_call(it, self.type_name(&own.ty)),
            ],
        )
    }

    /// A proof of each promise that the logic's `as_awaited` puts after the method's. `during` is the `dyn`'s lifetime.
    pub(super) fn show_future(
        &mut self,
        witness: &Type<'a>,
        it: Awaited<'a>,
        during: Expr<'a>,
    ) -> Result<Vec<Expr<'a>>, Unsupported> {
        let own = self.returned_forever(witness, it);
        if matches!(own.ty.named, HeadRef::Named(ty) if ty.item().hiding_function().is_none()) {
            return self.unsupported(
                "a `dyn` whose method returns a struct or an enum as its future; make that method an `async fn`",
            );
        }
        let mut shown = vec![
            self.show_goal(Goal::Need(Need::Part(own.family.clone(), FAMILY_TYPE)))?,
            self.show_goal(Goal::Need(Need::Part(own.bounds.clone(), it.drop.0)))?,
            self.show_goal(Goal::Need(Need::Part(own.bounds.clone(), it.future.0)))?,
        ];
        for (entry, bound) in [(0u32, &own.drop), (1, &own.future)] {
            shown.push(self.show_goal(Goal::Need(Need::Part(bound.clone(), 0)))?);
            shown.push(self.show_future_method(
                witness,
                it,
                during,
                (entry, self.concrete(bound)),
            )?);
        }
        Ok(shown)
    }

    /// `entry` is its position among a `dyn Future`'s methods.
    fn show_future_method(
        &mut self,
        witness: &Type<'a>,
        it: Awaited<'a>,
        during: Expr<'a>,
        (entry, table): (u32, Expr<'a>),
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, lifetimes, mut span) = (self.exprs, self.lifetimes_awaited(it), during);
        for &lifetime in lifetimes.iter().rev() {
            span = x.call("cut_short_by", &[lifetime, span]);
        }
        let own = self.returned_at(witness, it, &lifetimes);
        let object = self.object_for(&own, it);
        let methods = self.listed_methods(&object)?;
        let listed = self.found(methods.get(entry as usize), Flaw::IllTyped)?;
        let promiser = if entry == 0 { &own.drop } else { &own.future };

        let all = self.begin_for_all(count(lifetimes.len()), None);
        let promised = self.promised_code(listed, &own.ty, promiser, Span::Throughout(span));
        self.end_for_all(all)?;
        let ((code, shown), (_, called)) = (
            promised?,
            self.hidden_method(listed, &own.ty, promiser)?,
        );
        let kept = self.keeps_contract(listed, &called, &own.ty)?;
        let keeps = x.value(&[
            ("code", code),
            ("shown", shown),
            ("alike", x.constantly(x.refl())),
            ("kept", kept),
        ]);

        let described = self.object_term(&object)?;
        Ok(x.call(
            "promises_future",
            &[
                self.own_givens(),
                during,
                table,
                self.import(&quote::quote_id(listed.of.id()), &[]),
                x.number(listed.index),
                x.number(all.taken),
                self.for_any_call(it, self.type_name(&own.ty)),
                self.for_any_call(it, described),
                x.number(entry),
                x.refl(),
                self.for_any_call(it, keeps),
            ],
        ))
    }

    /// `dyn Future<Output = ..> + Drop`
    fn object_for(&mut self, own: &Returned<'a>, it: Awaited<'a>) -> Type<'a> {
        let output = self.resolved_part(&own.future, OUTPUT);
        let binding = self.formed(plain(Head::Binding(OUTPUT), Vec::new()), vec![output]);
        let bounds = vec![
            self.formed(listed(it.future.1), vec![binding]),
            self.formed(listed(it.drop.1), Vec::new())
        ];
        self.formed(plain(Head::Dyn, vec![self.exprs.list(&[])]), bounds)
    }

    // The caller

    pub(crate) fn is_of_opened_future(&self, witness: &Type<'a>) -> bool {
        self.openings.current().is_some()
            && matches!(&self.in_own_scope(witness), Ok((terms, value, _)) if terms.future_opened_by(value).is_some())
    }

    pub(crate) fn refuse_unboxed(&self, witness: &Type<'a>) -> Result<(), Unsupported> {
        if self.is_of_opened_future(witness) {
            self.unsupported(UNBOXED)
        } else {
            Ok(())
        }
    }

    /// The promise at this position lasts while the `dyn` and the lifetimes of the method's call do.
    pub(crate) fn show_opened_future(
        &mut self,
        position: Expr<'a>,
        promise: &Constraint<'a>,
        witness: &Type<'a>,
        span: Span<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, Span::Throughout(shorter), Some(mut within)) = (
            self.exprs,
            span,
            self.within_promised(promise, span)?,
        ) else {
            return self.unsupported(UNBOXED);
        };
        self.rule_out_debts();

        let lifetimes = self.lifetimes_given(witness);
        let mut meet = x.call(
            "future_span",
            &[self.own_givens(), position, x.list(&lifetimes)],
        );
        for &lifetime in lifetimes.iter().rev() {
            within = x.call(
                "within_cut",
                &[lifetime, meet, self.span_bound(shorter, lifetime)?, within],
            );
            meet = x.call("cut_short_by", &[lifetime, meet]);
        }
        Ok(x.call(
            "future_lasts",
            &[
                self.own_givens(),
                position,
                x.list(&lifetimes),
                shorter,
                x.refl(),
                within,
                x.refl(),
            ],
        ))
    }
}

fn plain<'a>(head: Head, lifetimes: Vec<Expr<'a>>) -> Outline<'a> {
    Outline {
        head: HeadRef::Plain(head),
        lifetimes,
        levels: Vec::new(),
    }
}

fn listed<'a>(bound: BoundRef<'a>) -> Outline<'a> {
    let levels = vec![Some(Level::LOGIC); bound.of.item().generics().levels().len()];
    Outline {
        head: HeadRef::Bound {
            of: bound.of,
            binds: 0,
            has_self: false,
        },
        lifetimes: Vec::new(),
        levels,
    }
}
