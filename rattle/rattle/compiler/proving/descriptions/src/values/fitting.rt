// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The trait solver finds the witnesses inside an impl without their lifetimes. This fills those in, from
//! the bound that each witness meets. It replaces only what has a [`Region::Unknown`].

use super::{Arguments, Node, Region, Value, Values};
use crate::Error;
use types::{BoundRef, Head, HeadRef, ImplRef, Lifetime, ParameterRef, PartRef, TypeRef};

/// An impl whose own witnesses are being fitted.
#[derive(Drop)]
struct Fitting<'a> {
    it: ImplRef<'a>,
    at: Arguments<'a>,
    /// The index of the first parameter that isn't done.
    next: usize,
}

impl<'a> Values<'a> {
    /// Like [`Values::part`], but it fits a witness to the bound that the owner's trait declares.
    pub fn fitted_part(&mut self, owner: &Value<'a>, index: usize) -> Result<Value<'a>, Error> {
        let part = self.part(owner, index)?;
        if let Node::Built(HeadRef::Impl(it), at) = owner.as_added()
            && let Some(own) = it.with_trait()
            && let Some(PartRef::Witness(bound)) = own.bound.of.parts().get(index).copied()
            && !self.is_known(&part)
        {
            let mut of_trait = self.arguments_of(own.bound.ty, at)?;
            of_trait.values.push(owner.clone());
            if let Some(outermost) = self.start_fitting(&part, bound, &of_trait)? {
                return self.fit_witnesses(outermost);
            }
        }
        Ok(part)
    }

    fn is_known(&self, value: &Value<'a>) -> bool {
        !self.regions_in(value).contains(&Region::Unknown)
    }

    /// Matches an impl's header with its bound. It leaves the witness of a `for<..>` bound as it is.
    fn start_fitting(
        &mut self,
        witness: &Value<'a>,
        bound: BoundRef<'a>,
        outer: &Arguments<'a>,
    ) -> Result<Option<Fitting<'a>>, Error> {
        let Node::Built(HeadRef::Impl(it), mut at) = self.node(witness) else {
            return Ok(None);
        };
        if bound.binds > 0 || self.is_known(witness) {
            return Ok(None);
        }

        let header = it.implements().ok_or(Error::NotDescribedYet)?;
        let wanted = self.arguments_of(bound.ty, outer)?;
        self.match_types(match_lifetimes(header, &wanted, &mut at), &mut at);
        Ok(Some(Fitting { it, at, next: 0 }))
    }

    fn fit_witnesses(&mut self, mut current: Fitting<'a>) -> Result<Value<'a>, Error> {
        let mut waiting = Vec::new();
        loop {
            let Some(argument) = current.at.values.get(current.next) else {
                let fitted = self.add(Node::Built(HeadRef::Impl(current.it), current.at.clone()));
                let Some((outer, bound)) = waiting.pop() else {
                    return Ok(fitted);
                };
                current = outer;
                self.set_witness(&mut current, bound, fitted)?;
                continue;
            };

            let parameters = current.it.item().parameters();
            if let Some(ParameterRef::Witness(bound)) = parameters.get(current.next).copied()
                && let Some(inner) = self.start_fitting(argument, bound, &current.at)?
            {
                waiting.push((std::mem::replace(&mut current, inner), bound));
            } else {
                current.next = current.next.saturating_add(1);
            }
        }
    }

    /// Only the witness decides the `T` of `I: Iterator<Item = T>`.
    fn set_witness(
        &mut self,
        fitting: &mut Fitting<'a>,
        bound: BoundRef<'a>,
        witness: Value<'a>,
    ) -> Result<(), Error> {
        for child in bound.ty.children() {
            if let (Head::Binding(index), Some(written)) = (child.head(), child.only_child())
                && let Some(PartRef::Type(_)) = bound.of.parts().get(index as usize)
            {
                let given = self.part(&witness, index as usize)?;
                self.match_types(vec![(written, &given)], &mut fitting.at);
            }
        }

        let argument = fitting.at.values.get_mut(fitting.next);
        *argument.ok_or(Error::NoPlace)? = witness;
        fitting.next = fitting.next.saturating_add(1);
        Ok(())
    }

    /// Matches types that an impl writes with their values, to set its arguments. It doesn't look into
    /// a witness, a projection, a pointer or a `dyn`.
    fn match_types(&self, mut pending: Vec<(TypeRef<'a>, &Value<'a>)>, at: &mut Arguments<'a>) {
        while let Some((written, given)) = pending.pop() {
            match written.head() {
                Head::Parameter(index) => {
                    if let Some(own) = at.values.get_mut(index as usize)
                        && self.trait_of(own).is_none()
                        && !self.is_known(own)
                        && self.is_known(given)
                    {
                        *own = given.clone();
                    }
                }
                Head::Array | Head::Named(_) | Head::Reference(_) | Head::Tuple => {
                    if let Some((head, inner)) = given.as_added().spelled_out()
                        && head == written.head()
                    {
                        pending.append(&mut match_lifetimes(written, inner, at));
                    }
                }
                _ => {}
            }
        }
    }
}

/// The same for a type's own lifetimes. It gives each of its children, with that one's value.
fn match_lifetimes<'v, 'a>(
    written: TypeRef<'a>,
    given: &'v Arguments<'a>,
    at: &mut Arguments<'a>,
) -> Vec<(TypeRef<'a>, &'v Value<'a>)> {
    for (lifetime, region) in written.lifetimes().iter().zip(given.regions.iter()) {
        if let Lifetime::Declared(index) = *lifetime
            && let Some(own) = at.regions.get_mut(index as usize)
            && *own == Region::Unknown
        {
            *own = region.clone();
        }
    }
    written.children().zip(given.values.iter()).collect()
}
