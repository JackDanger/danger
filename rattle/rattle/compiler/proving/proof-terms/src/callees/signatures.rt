// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's method that is more general in its lifetimes than its trait's.
//!
//! A bound needs exactly the trait's contract. A method has that if only its result lasts longer, or at
//! some choice of its own lifetimes.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::ghosts::is_of_closure;
use crate::callees::relaxed::{Span, list_regions};
use crate::callees::showing::{Goal, Next};
use crate::items::{Callable, Member};
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use borrowck::Atom;
use statements::{Arguments, Region, has_longer_result, is_of_owner};
use types::{FunctionRef, OwnerRef};

const UNLIKE_TRAIT: &str =
    "a method whose lifetimes differ from its trait's; write them as the trait does";

/// How a method's contract differs from its trait's.
#[derive(Drop)]
struct Difference {
    /// How many lifetimes each inherits.
    of_impl: usize,
    of_trait: usize,
    /// What stands for each of the method's own lifetimes, and for each of those of the trait's method.
    own: (Vec<Region>, Vec<Region>),
    /// Each lifetime in the method's signature, with the one that the trait has there.
    pairs: Vec<(Region, Region)>,
    /// The sides of the method's bounds between lifetimes, and of the trait's.
    bounds: (Vec<Region>, Vec<Region>),
}

impl Difference {
    /// What the trait has in the first place that has this one, if each call picks it.
    fn in_trait(&self, own: Region) -> Region {
        if !matches!(own, Region::OfCall(_)) {
            return own;
        }
        for pair in &self.pairs {
            if pair.0 == own {
                return pair.1;
            }
        }
        Region::Static
    }

    /// Whether those lifetimes make the two the same.
    fn can_narrow(&self) -> bool {
        for pair in &self.pairs {
            if self.in_trait(pair.0) != pair.1 {
                return false;
            }
        }

        let mut sides = Vec::new();
        for side in &self.bounds.0 {
            sides.push(self.in_trait(*side));
        }
        sides == self.bounds.1
    }
}

/// The lifetimes at which a method has its trait's contract.
#[derive(Drop)]
pub(crate) struct Narrowing<'a> {
    /// How many a call of the trait's method picks.
    picked: usize,
    fixed: Vec<Expr<'a>>,
    /// Of each of the method's, among those that a call picks and then the fixed ones.
    positions: Vec<Expr<'a>>,
}

impl<'a> Builder<'a> {
    /// What a callee's contract says that it returns.
    pub(crate) fn stated_result(&mut self, called: &Called<'a>) -> Result<Type<'a>, Unsupported> {
        if let Some(result) = self.result_as_closure(called) {
            return Ok(result);
        }
        if !has_longer_result(called.function.declared) {
            let output = called.function.seen.signature().output;
            let written = self.type_of_callee(output, &called);
            return Ok(self.normalized(&written));
        }

        let mut terms = self.scope_of(called.function)?;
        let own = terms.scope.own();
        let result = self.stated(terms.result(called.function.declared, &own))?;
        Ok(self.at_arguments(&mut terms, &result, called))
    }

    /// The same of the function itself.
    pub(crate) fn own_result(&mut self) -> Result<Type<'a>, Unsupported> {
        if !has_longer_result(self.own.declared) {
            return Ok(self.plain_type(self.function.result()));
        }

        let mut own = self.itself();
        for (index, lifetime) in own.lifetimes.iter_mut().enumerate() {
            *lifetime = self
                .exprs
                .list(&[self.key(Some(Atom::Parameter(count(index))))]);
        }
        self.stated_result(&own)
    }

    /// There is none if it has its trait's contract as it is.
    pub(crate) fn narrowing(
        &self,
        method: &Called<'a>,
        member: Member<'a>,
    ) -> Result<Option<Narrowing<'a>>, Unsupported> {
        let Some(it) = &self.difference(method.function, member)? else {
            return Ok(None);
        };
        if !it.can_narrow() || self.is_in_cycle(method) {
            self.check_signature(method.function, member)?;
        }

        let (terms, picked) = (self.scope_of(method.function)?, member.late_count());
        let (mut fixed, mut positions) = (Vec::new(), Vec::new());
        for index in 0..method.lifetimes.len().saturating_sub(it.of_impl) {
            let region = it.in_trait(Region::OfCall(count(index)));
            if let Region::OfCall(position) = region {
                positions.push(self.exprs.number(position));
            } else {
                positions.push(self.exprs.number(count(picked.saturating_add(fixed.len()))));
                fixed.push(self.translate_region(&terms, region, method, &[]));
            }
        }
        Ok(Some(Narrowing {
            picked,
            fixed,
            positions,
        }))
    }

    /// What its trait has in place of one of a method's lifetimes.
    pub(crate) fn region_in_trait(
        &self,
        method: Callable<'a>,
        member: Member<'a>,
        own: Region,
    ) -> Result<Region, Unsupported> {
        Ok(match &self.difference(method, member)? {
            Some(it) => it.in_trait(own),
            None => own,
        })
    }

    /// From what a call of the trait's method picks, to what the impl's does.
    fn narrowed_pick(&self, it: &Narrowing<'a>) -> Expr<'a> {
        let x = self.exprs;
        let picked = x.number(count(it.picked));
        x.call(
            "with_those_at",
            &[picked, x.list(&it.positions), x.list(&it.fixed)],
        )
    }

    fn written_callable(&mut self, method: &Called<'a>) -> Expr<'a> {
        let callable = self.callable_of_impl(method);
        if is_async(method) {
            self.exprs.call("ensuring_nothing", &[callable])
        } else {
            callable
        }
    }

    /// The rule that forgets what an `async` method promises of its future.
    pub(crate) fn ensuring_less(&mut self, method: &Called<'a>) -> Option<Expr<'a>> {
        if !is_async(method) {
            return None;
        }
        let x = self.exprs;
        Some(x.call(
            "by_ensuring_less",
            &[
                self.callable_of_impl(method),
                x.refl(),
                x.unit(),
                x.refl(),
                x.refl(),
            ],
        ))
    }

    fn callable_of_impl(&mut self, method: &Called<'a>) -> Expr<'a> {
        let generics = self.limited_generics(method);
        self.exprs.call(
            "callable_of_impl",
            &[self.contract(method.function), generics],
        )
    }

    /// The logic's `Callable` for an impl's method, with its trait's lifetimes.
    pub(crate) fn declared_callable(
        &mut self,
        method: &Called<'a>,
        member: Member<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, written) = (self.exprs, self.written_callable(method));
        let Some(it) = &self.narrowing(method, member)? else {
            return Ok(written);
        };
        let own = x.call("unranked_lifetimes", &[x.number(count(it.picked))]);
        Ok(x.call(
            "with_other_lifetimes",
            &[written, own, self.narrowed_pick(it)],
        ))
    }

    pub(crate) fn show_narrowed(
        &mut self,
        method: Called<'a>,
        it: &Narrowing<'a>,
        span: Span<'a>,
    ) -> Next<'a> {
        let written = self.written_callable(&method);
        self.at_fixed_lifetimes(
            (written, Goal::AsWritten(method, span)),
            (it.positions.as_slice(), it.fixed.as_slice()),
            self.narrowed_pick(it),
            span,
        )
    }

    /// Refuses a method whose contract isn't its trait's as it is.
    pub(crate) fn check_signature(
        &self,
        method: Callable<'a>,
        member: Member<'a>,
    ) -> Result<(), Unsupported> {
        match self.difference(method, member)? {
            Some(_) => self.unsupported(UNLIKE_TRAIT),
            None => Ok(()),
        }
    }

    /// A call gives the trait's lifetimes. Each of the method's own is the one that stands in its place.
    pub(crate) fn match_lifetimes(
        &self,
        called: &mut Called<'a>,
        member: Member<'a>,
    ) -> Result<(), Unsupported> {
        let Some(it) = self.difference(called.function, member)? else {
            return Ok(());
        };
        let (terms, mut lifetimes) = (self.scope_of(called.function)?, called.lifetimes.clone());

        for (lifetime, &own) in lifetimes.iter_mut().skip(it.of_impl).zip(it.own.0.iter()) {
            let region = it.in_trait(own);
            if it
                .pairs
                .iter()
                .any(|pair| pair.0 == own && pair.1 != region)
            {
                return self.unsupported(UNLIKE_TRAIT);
            }

            *lifetime = match it.own.1.iter().position(|other| *other == region) {
                Some(position) => self.call_lifetime(it.of_trait.saturating_add(position)),
                None => self.translate_region(&terms, region, called, &[]),
            };
        }
        called.lifetimes = lifetimes;
        Ok(())
    }

    /// The compiler writes a closure's methods and a hidden type's, so those have none.
    fn difference(
        &self,
        method: Callable<'a>,
        member: Member<'a>,
    ) -> Result<Option<Difference>, Unsupported> {
        let (OwnerRef::Impl(owner), Some(of)) = (method.declared.owner(), method.implemented())
        else {
            return Ok(None);
        };
        let mut terms = self.scope_of(method)?;
        if is_of_closure(&terms) || self.is_hidden_method(method) {
            return Ok(None);
        }

        let of_impl = owner.item().generics().lifetimes().len();
        let of_trait = of.item().generics().lifetimes().len();
        let (own, mut picked) = (terms.scope.own(), terms.scope.own());
        picked.regions.truncate(of_impl);
        for position in 0..member.lifetime_count().saturating_sub(of_trait) {
            picked.regions.push(Region::OfCall(count(position)));
        }
        if !statements::picked_lifetimes(method.item()).is_empty() {
            picked = terms.scope.own();
        }
        let Some((declared, at)) = self.stated(terms.as_declared(method.declared, &picked))? else {
            return Ok(None);
        };

        let stated = self.stated(terms.signature(method.declared, &own))?;
        let wanted = self.stated(terms.signature(declared, &at))?;
        let (mut found, mut others) = (Vec::new(), Vec::new());
        for (ty, other) in stated.iter().zip(wanted.iter()) {
            if ty.is_same_type(other) {
                list_regions(ty, &mut found);
                list_regions(other, &mut others);
            }
        }
        let bounds = (
            self.stated_bounds(method.declared, &own)?,
            self.stated_bounds(declared, &at)?,
        );
        if found == others && own.regions.len() == picked.regions.len() && bounds.0 == bounds.1 {
            return Ok(None);
        }
        let pairs = found.into_iter().zip(others.into_iter()).collect();
        Ok(Some(Difference {
            of_impl,
            of_trait,
            own: (
                own.regions.iter().skip(of_impl).copied().collect(),
                picked.regions.iter().skip(of_impl).copied().collect(),
            ),
            pairs,
            bounds,
        }))
    }

    /// The two sides of each bound between lifetimes that a call has to meet.
    fn stated_bounds(
        &self,
        function: FunctionRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Vec<Region>, Unsupported> {
        let mut sides = Vec::new();
        for (shorter, longer) in function.related_lifetimes() {
            if !is_of_owner(function, shorter, longer) {
                sides.push(self.stated(at.region(shorter))?);
                sides.push(self.stated(at.region(longer))?);
            }
        }
        Ok(sides)
    }
}

fn is_async(method: &Called<'_>) -> bool {
    matches!(method.function.declared.opaque(), Some(it) if matches!(it.ty.get().origin(), types::Origin::Coroutine(id) if id == method.function.id()))
}
