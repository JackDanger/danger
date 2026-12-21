// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each `T: 'a` in a signature gives.

ghost { from Rattle.descriptions.specs.Internal.Binders use Grows };

use crate::Error;
use crate::generics::lives::{Pairs, add_pair, inside};
use crate::generics::{Assumed, Generics};
use crate::outlives::are_of;
use crate::terms::{call, list, word};
use crate::values::related::Picker;
use crate::values::{Arguments, Region, Value};
use antt::Term;
use base::checked;
use types::{FunctionRef, KindRef, Lifetime};

/// A bound has no way to say that a picked lifetime outlives another, so no impl assumes it.
fn remove_picked(
    longer: &mut Vec<Region>,
    method: FunctionRef<'_>,
    at: &Arguments<'_>,
) -> Result<(), Error> {
    for index in method.picked_lifetimes() {
        let picked = at.region(Lifetime::Declared(checked::to_u32(index)))?;
        longer.retain(|it| *it != picked);
    }
    Ok(())
}

impl<'a> Generics<'a> {
    /// What each `T: 'a` gives in a signature. With a witness, the function is its trait's method.
    pub fn type_bounds(
        &mut self,
        function: FunctionRef<'a>,
        at: &Arguments<'a>,
        bound: Option<&Value<'a>>,
    ) -> Result<Pairs, Error>
        ensures { Grows self.old self.new }
    {
        let mut pairs = self.outer_type_bounds(function, at, bound)?;
        if let Some(tuple) = function.called_with() {
            let picker = match bound {
                Some(_) => Picker::Bound,
                None => Picker::Method,
            };
            let output = self.values.evaluate(function.signature().output, at)?;
            for (shorter, longer) in picker.related(&self.values.evaluate(tuple, at)?, &output) {
                add_pair(&mut pairs, &shorter, longer);
            }
        }
        Ok(pairs)
    }

    fn outer_type_bounds(
        &mut self,
        function: FunctionRef<'a>,
        at: &Arguments<'a>,
        bound: Option<&Value<'a>>,
    ) -> Result<Pairs, Error>
        ensures { Grows self.old self.new }
    {
        let mut pairs = Vec::new();
        if let Some(witness) = bound
            && self.lives.bound_of(witness).is_none()
        {
            for lifetime in function.outlived_by_self() {
                pairs.push((at.region(lifetime)?, self.lifetime_of_self(witness)));
            }
            self.add_ranked_pairs(witness, &mut pairs);
            return Ok(pairs);
        }

        // Any other function has the bounds between its own lifetimes among its generics.
        let with_regions = function.is_method() && !function.is_of_closure();
        for it in function.outliving_in_call() {
            let shorter = at.region(it.lifetime)?;
            if function.is_of_closure() && !matches!(shorter, Region::OfCall(_)) {
                continue;
            }

            let ty = self.values.evaluate(it.ty, at)?;
            let mut all = self.lives_in(&self.components_of(&ty), with_regions);
            remove_picked(&mut all, function, at)?;
            if all.is_empty() && it.is_of_receiver {
                pairs.push((shorter.clone(), Region::Static));
            }
            for longer in all {
                add_pair(&mut pairs, &shorter, longer);
            }
        }

        if let Some(witness) = bound {
            self.add_ranked_pairs(witness, &mut pairs);
        }
        Ok(pairs)
    }

    /// What a bound's arguments imply of the lifetimes that it is for all of.
    fn add_ranked_pairs(&self, bound: &Value<'a>, pairs: &mut Pairs) {
        for (witness, shorter, ty) in &self.lives.ranked {
            if bound.is(witness) {
                for longer in self.lives_in(&self.components_of(ty), true) {
                    add_pair(pairs, shorter, longer);
                }
            }
        }
    }

    /// Whether it is a generic method's own type parameter that outlives something.
    pub(crate) fn is_outliving_parameter(&self, ty: &Value<'a>) -> bool {
        let KindRef::Function(method) = self.item.kind() else {
            return false;
        };
        for (index, _) in method.outliving_parameters() {
            if self.is_parameter(index as usize, ty) {
                return true;
            }
        }
        false
    }

    fn is_parameter(&self, index: usize, ty: &Value<'a>) -> bool {
        matches!(self.own.values.get(index), Some(own) if own.is(ty))
    }

    /// The pairs on those, which come last. The item is the method.
    pub fn own_type_bounds(&self, method: FunctionRef<'a>) -> Result<Vec<Term>, Error> {
        let (mut pairs, mut described) = (Vec::new(), Vec::new());
        for (index, lifetime) in method.outliving_parameters() {
            for (subject, _, life) in &self.lives.of_witnesses {
                if self.is_parameter(index as usize, subject) {
                    add_pair(&mut pairs, &self.own.region(lifetime)?, life.clone());
                }
            }
        }
        for (shorter, longer) in &pairs {
            described.push(Term::pair(shorter.describe(), longer.describe()));
        }
        Ok(described)
    }

    /// Adds the others to the header.
    pub fn add_type_bounds(&mut self, function: FunctionRef<'a>) -> Result<(), Error> {
        let mut pairs = Vec::new();
        for (shorter, longer) in &self.lives.related {
            add_pair(&mut pairs, shorter, longer.clone());
        }
        for (ty, lifetime) in function.outliving_in_witness() {
            let (shorter, value) = (
                self.own.region(lifetime)?,
                self.values.evaluate(ty, &self.own)?,
            );
            for longer in self.lives_in(&self.components_of(&value), false) {
                if !matches!(shorter, Region::OfCall(_)) {
                    add_pair(&mut pairs, &shorter, longer);
                }
            }
        }

        for (shorter, longer) in &pairs {
            let both = vec![shorter.describe(), longer.describe()];
            self.add_where(call(word("where_outlived_by"), both));
        }
        for bound in self.joint_bounds() {
            self.add_where(bound);
        }
        Ok(())
    }

    /// A borrow of an associated type that takes lifetimes also ends within those.
    fn lent_within(
        &self,
        bound: &Assumed<'a>,
        method: FunctionRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Pairs, Error> {
        let mut pairs = Vec::new();
        for longer in &self.given_to_subject(bound) {
            for lifetime in method.outlived_by_self() {
                pairs.push((at.region(lifetime)?, longer.clone()));
            }
        }
        Ok(pairs)
    }

    /// If a bound's arguments have several lifetimes, its associated types outlive their meet.
    fn joint_bounds(&self) -> Vec<Term> {
        let mut bounds = Vec::new();
        for (name, life) in &self.lives.variables {
            if *life != Region::Static
                && let Some(all) = self.outlived_by_associated(name)
                && all.len() > 1
            {
                let both = vec![super::meet(all), life.describe()];
                bounds.push(call(word("where_outlived_by"), both));
            }
        }
        bounds
    }

    /// Each method that assumes some `T: 'a`, by its index, with the bounds between lifetimes in its signature.
    pub(crate) fn implied_in(&mut self, bound: &Assumed<'a>) -> Result<Term, Error>
        ensures { Grows self.old self.new }
    {
        let mut each = Vec::new();
        for (index, method) in bound.of.methods().iter().enumerate() {
            let (at, mut pairs) = (inside(bound, Some(*method)), Vec::new());
            let mut of_types = self.type_bounds(*method, &at, Some(&bound.witness))?;
            if of_types.is_empty() && method.outlived_by_self().is_empty() {
                continue;
            }
            of_types.append(&mut self.lent_within(bound, *method, &at)?);

            for (shorter, longer) in &method.related_lifetimes() {
                if are_of(bound.of, *shorter, *longer) {
                    continue;
                }
                let (shorter, longer) = (at.region(*shorter)?, at.region(*longer)?);
                if matches!(longer, Region::Picked(_) | Region::Unknown)
                    || shorter == Region::Unknown
                {
                    return Err(Error::NotDescribedYet);
                }
                pairs.push(Term::pair(shorter.describe(), longer.describe()));
            }
            for (shorter, longer) in &of_types {
                pairs.push(Term::pair(shorter.describe(), longer.describe()));
            }
            each.push(Term::pair(Term::Number(index as u64), list(pairs)));
        }
        Ok(list(each))
    }
}
