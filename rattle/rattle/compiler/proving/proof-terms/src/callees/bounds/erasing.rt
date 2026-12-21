// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Needs whose MIR types have a generic associated type at some lifetimes.
//!
//! In MIR, a constraint has `'static` for each lifetime that it binds, and what meets it may not. Both have
//! a path to the form with no lifetimes, so the proof of one is carried along those to the other.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::items::Member;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use crate::terms::naming::UNBOUND;
use statements::{Region, Sort, Terms, Value, late_lifetimes};
use types::{Head, HeadRef};

/// The paths from a method's MIR types to those at `'static`.
#[derive(Clone, Copy)]
struct ErasedSignature<'a> {
    parameters: Expr<'a>,
    result: Expr<'a>,
    /// Whether either has two different ends.
    is_needed: bool,
}

impl<'a> Builder<'a> {
    /// Whether any of the function's bounds leaves a generic associated type open.
    pub(crate) fn has_families(&self) -> bool {
        for slot in self.own_slots() {
            if matches!(slot.sort, Sort::ByLifetimes | Sort::Family) {
                return true;
            }
        }
        false
    }

    /// From its MIR type to the one at `'static`.
    fn erasure(&self, ty: &Type<'a>) -> Expr<'a> {
        match self.in_own_scope(ty) {
            Ok((mut terms, value, variables)) => self.import_stated(
                terms.erasure(&value),
                &variables,
            ),
            Err(_) => self.unstated(),
        }
    }

    /// A slice's law `is_slice`, which has its MIR type at `'static`.
    pub(crate) fn slice_law(&self, ty: &Type<'a>, is_mut: bool) -> Expr<'a> {
        let x = self.exprs;
        if !self.needs_erasing(&[ty.clone()]) {
            return x.constantly(x.refl());
        }
        let rule = if is_mut {
            "erased_mut_slice"
        } else {
            "erased_slice"
        };
        x.function(&["regions"], x.call(rule, &[self.erasure(ty)]))
    }

    /// For two types that differ only in their lifetimes.
    fn same_in_mir(&self, shown: &Type<'a>, wanted: &Type<'a>) -> Expr<'a> {
        self.exprs.call(
            "through_static",
            &[self.erasure(shown), self.erasure(wanted)],
        )
    }

    pub(crate) fn without_lifetimes(&self, ty: &Type<'a>, bound: &[Expr<'a>]) -> Type<'a> {
        let mut pairs = Vec::new();
        for lifetime in bound {
            pairs.push((*lifetime, self.exprs.list(&[])));
        }
        self.with_lifetimes(ty, &pairs)
    }

    /// A witness that is for all lifetimes has its parts at `'static`, though a callee may fix those.
    pub(crate) fn part_need(
        &mut self,
        terms: &mut Terms<'a>,
        (bound, index): (&Value<'a>, u32),
        called: &Called<'a>,
    ) -> Need<'a> {
        let witness = self.at_arguments(terms, bound, called);
        if self.has_families()
            && !matches!(witness.head, Head::BuiltIn(_))
            && !terms.scope.is_family(bound)
            && let Some(written) = &self.tried(terms.scope.part(bound, index))
            && !terms.scope.is_family(written)
        {
            let (wanted, part) = (
                self.at_arguments(terms, written, called),
                self.resolved_part(&witness, index),
            );
            if self.needs_erasing(&[wanted.clone(), part.clone()])
                && self.lifetimes_in(&wanted) != self.lifetimes_in(&part)
            {
                let paths = [self.exprs.refl(), self.same_in_mir(&part, &wanted)];
                return Need::ErasedPart(self.exprs.call("erased_part", &paths), witness, index);
            }
        }
        Need::Part(witness, index)
    }

    /// An impl's part, if either of the two has such a type.
    fn part_to_erase(&mut self, witness: &Type<'a>, index: u32) -> Option<Type<'a>> {
        if !self.has_families() || !matches!(witness.head, Head::Impl(_)) {
            return None;
        }
        let part = self.resolved_part(witness, index);
        if self.needs_erasing(&[witness.clone(), part.clone()]) {
            Some(part)
        } else {
            None
        }
    }

    /// An impl may name one such type at several lifetimes, so its part is found at `'static`.
    pub(crate) fn show_erased_part(
        &mut self,
        witness: &Type<'a>,
        index: u32,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let Some(part) = self.part_to_erase(witness, index) else {
            if self.is_known_part(witness, index)? {
                return Ok(self.by_evidence(x.call("from_part", &[self.identity()])));
            }
            let proof = self.show_part(witness, index, self.premises())?;
            return Ok(x.call("has_that_part", &[proof]));
        };

        let plain = self.at_static(witness);
        let (plain_part, shown) = (
            self.resolved_part(&plain, index),
            self.show_part(&plain, index, self.premises())?,
        );
        Ok(x.call(
            "erased_part",
            &[
                self.same_in_mir(&plain, witness),
                self.same_in_mir(&plain_part, &part),
                x.call("has_that_part", &[shown]),
            ],
        ))
    }

    /// A need for all of `bound` names each witness once, at `'static`. This rule moves it to them.
    pub(crate) fn erasing_for_all(
        &mut self,
        need: &Need<'a>,
        bound: &[Expr<'a>],
    ) -> Option<Expr<'a>> {
        let (
            x,
            (Need::Part(witness, _) | Need::Method(witness, _) | Need::GenericMethod(witness, _)),
        ) = (self.exprs, need) else {
            return None;
        };
        let wanted = self.without_lifetimes(witness, bound);
        let Need::Part(_, index) = need else {
            if !self.needs_erasing(&[witness.clone()]) {
                return None;
            }
            let same = self.same_in_mir(witness, &wanted);
            return Some(match need {
                Need::GenericMethod(..) => x.call("erased_generic", &[same, x.refl()]),
                _ => x.call("erased_method", &[same, x.refl(), x.refl()]),
            });
        };

        let part = self.part_to_erase(witness, *index)?;
        let wanted_part = if matches!(part.head, Head::Impl(_) | Head::BuiltIn(_)) {
            self.without_lifetimes(&part, bound)
        } else {
            part.clone()
        };
        Some(x.call(
            "erased_part",
            &[
                self.same_in_mir(witness, &wanted),
                self.same_in_mir(&part, &wanted_part),
            ],
        ))
    }

    /// The rule that gives a method the MIR types that a bound wants, if they differ.
    pub(crate) fn erasing_method(
        &self,
        witness: &Type<'a>,
        member: Member<'a>,
        wanted: &Type<'a>,
        ranked: &[Expr<'a>],
    ) -> Option<Expr<'a>> {
        if !self.has_families() {
            return None;
        }
        let (x, from, to) = (
            self.exprs,
            self.erased_signature(witness, member, &[])?,
            self.erased_signature(wanted, member, ranked)?,
        );
        if !from.is_needed && !to.is_needed && !self.needs_erasing(&[witness.clone()]) {
            return None;
        }
        Some(x.call(
            "erased_method",
            &[
                self.same_in_mir(witness, wanted),
                x.call("through_static", &[from.parameters, to.parameters]),
                x.call("through_static", &[from.result, to.result]),
            ],
        ))
    }

    /// `ranked` has the lifetimes that the witness is for all of.
    fn erased_signature(
        &self,
        witness: &Type<'a>,
        member: Member<'a>,
        ranked: &[Expr<'a>],
    ) -> Option<ErasedSignature<'a>> {
        let (x, (mut terms, value, mut variables)) = (self.exprs, self.in_own_scope(witness).ok()?);
        let chosen = self
            .evaluate_all(&mut terms, ranked, &[], &[], &mut variables)
            .ok()?;
        *variables.get_mut(UNBOUND)? = x.call("in_order", &[x.list(ranked)]);

        let (function, mut at) = match witness.named {
            HeadRef::Impl(owner) => (member.given_by(owner)?, value.arguments()),
            _ => (member.declared, self.tried(terms.scope.bound_of(&value))?.1),
        };
        let mut rest = chosen.regions.iter();
        for index in late_lifetimes(function.item()) {
            if let Some(region) = at.regions.get_mut(index) {
                *region = rest.next().copied().unwrap_or(Region::Static);
            }
        }
        while at.regions.len() < function.item().generics().lifetimes().len() {
            at.regions.push(Region::Static);
        }

        let signature = self.tried(terms.signature(function, &at))?;
        let (parameters, result) = self.tried(terms.erasure_of_signature(function, &at))?;
        Some(ErasedSignature {
            parameters: self.import(&parameters, &variables),
            result: self.import(&result, &variables),
            is_needed: signature.iter().any(|it| it.needs_erasing()),
        })
    }
}
