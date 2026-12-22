// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `match` or a `let` may leave out a variant that has a field of an empty type. Nothing binds that
//! field, so the enum's own facts rule the variant out.

use super::Says;
use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::Place;
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;

impl<'a> Builder<'a> {
    /// The place's variant has just been learned.
    pub(crate) fn note_empty_field(
        &mut self,
        name: &str,
        place: Place<'a>,
    ) -> Result<(), Unsupported> {
        let (x, ty) = (self.exprs, self.type_of(place));
        let (each, Some(known)) = (
            self.empty_variants(&ty),
            self.state.variant_at(place).cloned(),
        ) else {
            return Ok(());
        };
        if !matches!(each.get(known.variant as usize), Some(Some(_))) || !self.is_at_hand(place) {
            return Ok(());
        }

        let found = self.locate(place, 0, false)?;
        let (all, entry) = (
            self.recall(&ty, found),
            self.begin_entry(&format!("ranges-{name}")),
        );
        let never = x.call(
            "is_not_empty",
            &[
                self.which_are_empty(&each),
                self.value_at(place).model,
                x.ends(),
                x.number(known.variant),
                known.proof,
                x.refl(),
                x.field(all, "1"),
            ],
        );
        self.add_fact(entry, "field", Typed::fixed(x.library("Never")), never);
        Ok(())
    }

    /// A row's `Facts` and its law for them, if the type has such a variant.
    pub(super) fn describe_empty_variants(
        &mut self,
        ty: &Type<'a>,
    ) -> Option<(Expr<'a>, Expr<'a>)> {
        let (x, each, mut laws) = (self.exprs, self.empty_variants(ty), Vec::new());
        if each.iter().all(|it| it.is_none()) {
            return None;
        }
        for law in &each {
            laws.push(law.unwrap_or(x.library("others_owned")));
        }

        let empty = self.which_are_empty(&each);
        Some((
            x.call("valid_with", &[self.is_valid(ty), empty]),
            x.call(
                "variants_owned",
                &[self.declared(ty), empty, x.nested(&laws, x.unit())],
            ),
        ))
    }

    pub(super) fn has_empty_variant(&mut self, ty: &Type<'a>) -> bool {
        self.empty_variants(ty).iter().any(|it| it.is_some())
    }

    fn which_are_empty(&self, each: &[Option<Expr<'a>>]) -> Expr<'a> {
        let mut empty = Vec::new();
        for law in each {
            empty.push(self.exprs.truth(law.is_some()));
        }
        self.exprs.list(&empty)
    }

    /// For each variant of an enum, the proof that nothing owns its fields, if one is empty.
    fn empty_variants(&mut self, ty: &Type<'a>) -> Vec<Option<Expr<'a>>> {
        let (x, mut each) = (self.exprs, Vec::new());
        if !matches!(
            self.says(ty),
            Says::IsValid {
                shows_fields: false
            }
        ) {
            return each;
        }

        for fields in &self.field_types(ty) {
            let mut law = None;
            for field in fields.iter().rev() {
                if matches!(self.says(field), Says::IsAbsurd) {
                    let is_empty = x.call("empty_owned", &[self.declared(field), x.refl()]);
                    law = Some(x.call("first_is_empty", &[is_empty]));
                } else if let Some(later) = law {
                    law = Some(x.call("later_is_empty", &[later]));
                }
            }
            each.push(law);
        }
        each
    }
}
