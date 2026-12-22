// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds of a `type Edges<'a> where Self: 'a` are asked only at the lifetimes that `Self` outlives.

use crate::Error;
use crate::generics::by_lifetimes::lifetimes_taken;
use crate::generics::lives::Lives;
use crate::generics::{Assumed, Generics};
use crate::terms::{list, word};
use crate::values::{Arguments, Region, Value, Values};
use antt::Term;
use types::{BoundRef, TypeRef};

impl<'a> Lives<'a> {
    /// Gives their position in `provisos`.
    pub(crate) fn add_provisos(
        &mut self,
        values: &mut Values<'a>,
        provisos: Vec<(TypeRef<'a>, u32)>,
        at: &Arguments<'a>,
    ) -> Result<usize, Error> {
        let mut each = Vec::new();
        for (ty, position) in provisos {
            each.push((
                Region::Argument(position as usize),
                values.evaluate(ty, at)?,
            ));
        }
        let position = self.provisos.len();
        self.provisos.push(each);
        Ok(position)
    }
}

impl<'a> Generics<'a> {
    /// Those of the item's next bound, if it is asked at each lifetime in turn. A generic method's own has none.
    pub(crate) fn provisos_of(&self, bound: BoundRef<'a>) -> Vec<(TypeRef<'a>, u32)> {
        let is_own = self.own.values.len() >= self.item.generics().inherited() as usize;
        if lifetimes_taken(bound).is_empty() || is_own && self.is_of_a_method() {
            return Vec::new();
        }
        bound.provisos()
    }

    pub(super) fn types_in_provisos(&self) -> Vec<Value<'a>> {
        let mut all = Vec::new();
        for each in &self.lives.provisos {
            for (_, ty) in each {
                all.push(ty.clone());
            }
        }
        all
    }

    /// At most one of the logic's `Also`.
    pub(super) fn said_by_provisos(&self, bound: &Assumed<'a>) -> Vec<Term> {
        let mut pairs = Vec::new();
        if let Some(position) = bound.provisos
            && let Some(each) = self.lives.provisos.get(position)
        {
            for (shorter, ty) in each {
                for longer in &self.lives_in(&self.components_of(ty), false) {
                    pairs.push(Term::pair(shorter.describe(), longer.describe()));
                }
            }
        }
        if pairs.is_empty() {
            return Vec::new();
        }
        vec![word("only_where").apply(list(pairs))]
    }
}
