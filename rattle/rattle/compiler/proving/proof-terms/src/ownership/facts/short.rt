// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A slice's length fits an `isize` if each element holds a scalar. Unless the elements are numbers, goals
//! know that only if the author gives `NAME-short_slices`.

use super::Says;
use crate::builder::Builder;
use crate::terms::expr::{Expr, count};
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use types::{Access, Head, Scalar};

/// A part of an element, with the variant and the field of each step to it.
type Reached<'a> = (Type<'a>, Vec<Expr<'a>>);

fn is_number(ty: &Type<'_>) -> bool {
    matches!(ty.head, Head::Scalar(it) if it != Scalar::Unit)
}

fn is_scalar(ty: &Type<'_>) -> bool {
    is_number(ty)
        || matches!(
            ty.form(),
            Form::Reference(Access::Shared | Access::Unique, _)
        )
}

impl<'a> Builder<'a> {
    pub(super) fn way_to_itself(&self, element: &Type<'a>) -> Option<Expr<'a>> {
        if is_number(element) {
            Some(self.exprs.list(&[]))
        } else {
            None
        }
    }

    pub(super) fn with_short_slices(&mut self, says: Says<'a>) -> Says<'a> {
        if let Says::IsSlice {
            is_mut,
            elements,
            ..
        } = &says
            && self.is_declared(&format!("{}-short_slices", self.name))
        {
            return Says::IsSlice {
                is_mut: *is_mut,
                elements: elements.clone(),
                to_scalar: self.way_to_scalar(&elements.target),
            };
        }
        says
    }

    fn way_to_scalar(&mut self, element: &Type<'a>) -> Option<Expr<'a>> {
        let mut pending: Vec<Reached<'a>> = vec![(element.clone(), Vec::new())];
        let mut seen = Vec::new();
        while let Some(part) = pending.pop() {
            if is_scalar(&part.0) {
                return Some(self.exprs.list(&part.1));
            }
            if self.sees_layout(&part.0) && self.is_first_visit(&part.0, &mut seen) {
                if let Some(way) = self.way_to_private(&part.0, &part.1) {
                    return Some(way);
                }
                let variants = self.field_types(&part.0);
                pending.append(&mut self.reached_fields(&variants, &part.1));
            }
        }
        None
    }

    fn sees_layout(&self, ty: &Type<'a>) -> bool {
        self.knows_fields(ty) && self.knows_associated_types(ty) && self.is_declared_here(ty)
    }

    /// Only the MIR has the types of another crate's private fields.
    fn way_to_private(&self, ty: &Type<'a>, way: &[Expr<'a>]) -> Option<Expr<'a>> {
        match ty.head {
            Head::Named(id) if self.has_hidden_fields(ty.named) => {
                let index = self.plan.scalar_field(id)?;
                Some(self.exprs.list(&self.way_through(way, 0, index)))
            }
            _ => None,
        }
    }

    fn way_through(&self, way: &[Expr<'a>], variant: usize, index: usize) -> Vec<Expr<'a>> {
        let (x, mut longer) = (self.exprs, way.to_vec());
        longer.push(x.pair(x.number(count(variant)), x.number(count(index))));
        longer
    }

    fn reached_fields(&self, variants: &[Vec<Type<'a>>], way: &[Expr<'a>]) -> Vec<Reached<'a>> {
        let mut all = Vec::new();
        for (variant, fields) in variants.iter().enumerate() {
            for (index, ty) in fields.iter().enumerate() {
                all.push((ty.clone(), self.way_through(way, variant, index)));
            }
        }
        all
    }

    /// The logic's `MayTakeRoom`.
    pub(super) fn takes_room(&self, element: &Type<'a>, to_scalar: Option<Expr<'a>>) -> Expr<'a> {
        let x = self.exprs;
        match to_scalar {
            Some(_) if is_scalar(element) => {
                x.call("scalar_takes_room", &[self.type_name(element), x.refl()])
            }
            Some(way) => x.call(
                "data_takes_room",
                &[self.declared(element), self.own_givens(), way, x.refl()],
            ),
            None => x.unit(),
        }
    }
}
