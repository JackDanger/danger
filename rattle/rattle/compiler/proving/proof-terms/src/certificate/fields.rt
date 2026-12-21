// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening a struct or an enum whose fields take a part of a bound, as one of type `T::Item` does.
//!
//! Its fields in MIR don't compute. The logic finds them from the bound, if a local holds the type.
//! Elaboration declares one for that.

use crate::Unsupported;
use crate::builder::Builder;
use crate::certificate::fixed_lifetimes::NO_FURTHER_POSITIONS;
use crate::terms::expr::Expr;
use crate::terms::forms::Form;
use crate::terms::instances::{Type, with_all_parts};
use goals::Use;
use types::{DataRef, Head, HeadRef, PartRef, TraitRef};

/// Such a type's name at `'static`, the local that holds it, and the list of its parts.
#[derive(Clone, Copy)]
pub(crate) struct HeldFields<'a> {
    name: Expr<'a>,
    local: Expr<'a>,
    given: Expr<'a>,
    /// Whether it has a lifetime only by a bound, and no position for that.
    lacks_a_position: bool,
}

impl<'a> Builder<'a> {
    pub(crate) fn show_held_fields(&mut self) -> Result<(), Unsupported> {
        for variable in self.function.all_variables() {
            let whole = self.variable_type(variable, &[]);
            let held = match whole.form() {
                Form::Array { element, .. } => element.clone(),
                _ => whole.clone(),
            };
            let Some(data) = self.with_open_fields(&held) else {
                continue;
            };
            if !self.is_in_local(variable) || self.held_fields(&held).is_some() {
                continue;
            }

            let ty = self.at_static(&held);
            let given = if self.has_hidden_fields(ty.named) {
                self.all_given_parts(data, &ty)?
            } else {
                self.given_parts(&ty, &data.parts_in_fields())?
            };
            // MIR has none of the lifetimes that a bound gives a part.
            let given = self
                .exprs
                .given("regions", self.exprs.library("no_regions"), given);
            let (name, local) = (self.type_name(&ty), self.local(variable));
            let lacks_a_position = self.note_fixed_slots(&ty);
            self.tables.held_fields.push(HeldFields {
                name,
                local,
                given,
                lacks_a_position,
            });
        }
        Ok(())
    }

    /// Its declaration, if its fields may not compute. Those of a closed type do.
    pub(super) fn with_open_fields(&self, ty: &Type<'a>) -> Option<DataRef<'a>> {
        let HeadRef::Named(it) = ty.named else {
            return None;
        };
        let data = self.seen(it);
        let may_name_parts = data.item().get().may_take_parts()
            && (self.has_hidden_fields(ty.named) || !data.parts_in_fields().is_empty());
        if may_name_parts && is_generic(ty) {
            Some(data)
        } else {
            None
        }
    }

    fn held_fields(&self, ty: &Type<'a>) -> Option<HeldFields<'a>> {
        let name = self.type_name(&self.at_static(ty));
        for it in &self.tables.held_fields {
            if it.name == name {
                return Some(*it);
            }
        }
        None
    }

    /// Whether its facts can be those of its fields.
    pub(crate) fn knows_fields(&self, ty: &Type<'a>) -> bool {
        if self.with_open_fields(ty).is_some() {
            return matches!(self.held_fields(ty), Some(held) if !held.lacks_a_position);
        }
        !matches!(ty.named, HeadRef::Named(it) if !self.seen(it).parts_in_fields().is_empty())
            || self.uses_its_impls(ty)
    }

    /// A closed type's fields compute only from the impls that the function's MIR needs.
    fn uses_its_impls(&self, ty: &Type<'a>) -> bool {
        for part in &with_all_parts(ty) {
            if let HeadRef::Impl(it) = part.named
                && let Some(of) = it.trait_of()
                && has_associated_type(of)
                && !self.planned.uses().contains(&Use::Impl(it.item().id()))
            {
                return false;
            }
        }
        true
    }

    /// That its fields in MIR are those of its name.
    pub(crate) fn has_its_fields(&self, givens: Expr<'a>, ty: &Type<'a>) -> Expr<'a> {
        let x = self.exprs;
        if self.with_open_fields(ty).is_none() {
            return x.refl();
        }
        let Some(held) = self.held_fields(ty) else {
            self.refuse("a field of an associated type, in a value that the function doesn't name");
            return x.refl();
        };
        if held.lacks_a_position {
            self.refuse(NO_FURTHER_POSITIONS);
        }

        x.apply(
            x.call("fields_through", &[givens, self.description(ty), held.name]),
            &[x.the("entry"), held.local, held.given, x.refl(), x.refl()],
        )
    }

    /// The same at its own lifetimes, where that is at `'static`.
    fn has_fields_at_lifetimes(&self, givens: Expr<'a>, ty: &Type<'a>) -> Expr<'a> {
        let (x, known) = (self.exprs, self.has_its_fields(givens, ty));
        if known != x.refl()
            && self.has_families()
            && let Some(held) = self.held_fields(ty)
            && let Some((whole, each)) = self.erasures_of_fields(ty)
        {
            let at_static = [givens, self.description(ty), held.name];
            return x.apply(
                x.call(
                    "fields_along",
                    &[givens, self.description(ty), self.type_name(ty)],
                ),
                &[
                    x.call("its_mir", &at_static),
                    x.call("its_fields", &at_static),
                    known,
                    whole,
                    each,
                ],
            );
        }
        known
    }

    /// The paths from its MIR type, and from its fields', to those at `'static`.
    fn erasures_of_fields(&self, ty: &Type<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        let (x, data) = (self.exprs, self.with_open_fields(ty)?);
        let (mut terms, value, variables) = self.in_own_scope(ty).ok()?;
        let mut at = value.arguments();
        self.tried(terms.scope.fit_witnesses(data.item(), &mut at))?;

        let (mut variants, mut all) = (data.variants(), x.refl());
        while let Some((_, mut fields)) = variants.pop() {
            let mut each = x.refl();
            while let Some(field) = fields.pop() {
                let part = self.tried(terms.scope.evaluate(field, &at))?;
                let path = self.import_stated(terms.erasure(&part), &variables);
                each = x.call("same_items", &[path, each]);
            }
            all = x.call("same_items", &[each, all]);
        }
        Some((self.import_stated(terms.erasure(&value), &variables), all))
    }

    /// The logic's `MirAgrees`.
    pub(crate) fn mir_agrees(&self, givens: Expr<'a>, ty: &Type<'a>) -> Expr<'a> {
        let (x, fields) = (self.exprs, self.has_fields_at_lifetimes(givens, ty));
        if fields == x.refl() {
            return fields;
        }
        x.call(
            "agrees_through",
            &[
                givens,
                self.description(ty),
                self.type_name(ty),
                fields,
                x.refl(),
            ],
        )
    }
}

fn has_associated_type(of: TraitRef<'_>) -> bool {
    for part in &of.parts() {
        if !matches!(part, PartRef::Witness(_)) {
            return true;
        }
    }
    false
}

fn is_generic(ty: &Type<'_>) -> bool {
    for part in &with_all_parts(ty) {
        if matches!(part.head, Head::Parameter(_)) {
            return true;
        }
    }
    false
}
