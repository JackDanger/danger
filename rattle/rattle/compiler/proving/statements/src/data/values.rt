// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a clause sees of a struct or an enum.

use crate::data::held::{bind_described, described_in};
use crate::data::rings::{InBlock, plain_name};
use crate::data::{Data, Meaning, is_among, is_phantom, member_over_types, model_member, types_held};
use crate::names::{Library, Named, apply_all, list, logic, name_of};
use crate::scope::{Shape, Value};
use crate::stating::Stated;
use crate::terms::Selection;
use crate::{Error, Feature};
use antt::Term;
use base::Name;
use std::collections::BTreeSet;
use types::{DataRef, Field, Head, ItemKind, ItemRef, LangItem, TypeRef, Variant};

impl<'w, 'a> Data<'w, 'a> {
    pub(crate) fn define_values(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let reached = own_types_reached(self.ty);
        let has_makers = matches!(self.meaning, Meaning::Fields | Meaning::Model(_));
        if has_makers
            && self.ring.is_none()
            && (self.members.is_empty()
                || self.members.iter().any(|it| {
                    it.get().proof_view() != types::ProofView::Plain
                        && !stated.described.contains(&it.id())
                }))
            && is_mutually_recursive(self.ty, &reached)
        {
            return Err(Error::Unsupported(Feature::UnmodeledRing));
        }

        let binders = self.terms.bind(Selection::Types, 0)?;
        let value = match self.meaning {
            Meaning::BuiltIn(name) => apply_all(
                logic(&format!("{name}-Value")),
                locals(0, binders.len()),
            ),
            Meaning::Model(description) | Meaning::Owns(description) => member_over_types(
                description,
                "Value",
            )?,
            Meaning::Fields | Meaning::Empty | Meaning::Unseen => {
                let part = declared_part(self.written.item);
                let held = described_in(self.ty, &stated.described);
                self.declare(stated, part, &held)?;

                let mut arguments = self.without_phantoms(binders.len());
                for item in &held {
                    arguments.push(self.values_of_held(*item)?);
                }
                apply_all(Library::Values.cite(self.written.item, part), arguments)
            }
        };
        self.written.define(
            stated,
            Library::Contracts,
            "Value",
            binders,
            Term::Universe(0),
            value,
        );

        if has_makers {
            for (variant, typed) in self.ty.variants_with_fields() {
                self.define_maker(stated, variant, &typed)?;
            }
        }
        self.define_ring(stated)?;
        self.define_invariant(stated)
    }

    /// This many variables, with `⊤` for each that is a phantom parameter.
    fn without_phantoms(&self, count: usize) -> Vec<Term> {
        let mut arguments = Vec::new();
        for (index, parameter) in self.written.item.generics().parameters().iter().enumerate() {
            if is_phantom(self.ty, index) {
                arguments.push(logic("⊤"));
            } else if matches!(parameter, types::Parameter::Type(_)) {
                let own = Term::Local(arguments.len());
                arguments.push(own);
            }
        }
        let first = arguments.len();
        arguments.append(&mut locals(first, count.saturating_sub(first)));
        arguments
    }

    /// Its type parameters, which are the first variables, and the described types that it holds.
    fn declared_arguments(&self, count: usize, stated: &Stated) -> InBlock<'a> {
        InBlock {
            variables: count,
            described: described_in(self.ty, &stated.described),
        }
    }

    /// What its declaration binds for those.
    pub(super) fn declared_binders(&mut self) -> Result<Named, Error> {
        let mut binders = self.terms.bind(Selection::Types, 0)?;
        bind_described(&mut binders, &described_in(self.ty, &self.terms.described))?;
        Ok(binders)
    }

    /// A leader's `ring` lists its members' values.
    fn define_ring(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Types, 0)?;
        if self
            .members
            .first()
            .is_some_and(|leader| leader.id() == self.id())
        {
            let mut members = Vec::new();
            for member in &self.members {
                let values = Library::Contracts.cite(member.item().path(), "Value");
                members.push(apply_all(values, locals(0, binders.len())));
            }
            let ty = quote::cite("std", "List", "List").apply(Term::Universe(0));
            self.written.define(
                stated,
                Library::Contracts,
                "ring",
                binders,
                ty,
                list(members),
            );
        }
        Ok(())
    }

    /// Every clause can name these types and their constructors.
    fn is_in_prelude(&self) -> bool {
        matches!(
            self.written.item.lang(),
            Some(LangItem::Option | LangItem::Poll | LangItem::Result)
        )
    }

    /// A struct is a record, unless it is recursive.
    pub(crate) fn is_record(&self) -> bool {
        !self.definition.is_enum() && !self.is_recursive()
    }

    fn declare(
        &mut self,
        stated: &mut Stated,
        part: &str,
        held: &[ItemRef<'a>],
    ) -> Result<(), Error> {
        let (home, early) = (Library::Values, Some(self.written.item.krate()));
        let mut binders = self.terms.bind(Selection::Types, 0)?;
        bind_described(&mut binders, held)?;
        self.terms.described = stated.described.clone();

        let fixed = match self.meaning {
            Meaning::Empty => Some("⊤"),
            Meaning::Unseen => Some("Unseen"),
            _ => None,
        };
        if let Some(values) = fixed {
            self.written.define(
                stated,
                home,
                part,
                binders,
                Term::Universe(0),
                logic(values),
            );
            return Ok(());
        }

        if let Some(ring) = &self.ring.clone() {
            return self.declare_in_ring(ring, stated);
        }

        if self.is_in_prelude() {
            let known = apply_all(logic(self.written.item.name()), locals(0, binders.len()));
            self.written
                .define(stated, home, part, binders, Term::Universe(0), known);
            return Ok(());
        }

        let mut constructors = Named::new();
        for (variant, typed) in self.ty.variants_with_fields() {
            let mut fields = Named::new();
            for &(field, declared) in typed.iter() {
                let ty = self.field_type(declared)?;
                fields.push(
                    &field_name(field),
                    self.terms.value_type_in(&self.without_boxes(&ty)?, early)?,
                );
            }

            if self.is_record() {
                // antt refuses a field with a parameter's name.
                let binders = binders.apart_from(&fields);
                let record = Term::Declared(Box::new(fields.into_fields()));
                self.written
                    .define(stated, home, part, binders, Term::Universe(0), record);
                return Ok(());
            }

            let own = apply_all(home.cite(self.written.item, part), locals(0, binders.len()));
            constructors.push(plain_name(self.ty, variant), fields.into_pis(own));
        }

        self.written.define(
            stated,
            home,
            part,
            binders,
            Term::Universe(0),
            Term::Data(Box::new(constructors.into_fields())),
        );
        Ok(())
    }

    fn define_maker(
        &mut self,
        stated: &mut Stated,
        variant: &Variant,
        typed: &[(&'a Field, TypeRef<'a>)],
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Types, 0)?;
        let fields = self.field_binders(typed)?;
        let given = locals(binders.len(), fields.len());

        let body = match self.meaning {
            Meaning::Model(description) => member_over_types(description, model_member(variant))?,
            _ if let Some(ring) = &self.ring => {
                let member = ring.member(self.id()).ok_or(Error::NeedsModel)?;
                let found = member
                    .constructors
                    .iter()
                    .find(|it| it.variant.name() == variant.name());
                let at = self.declared_arguments(binders.len(), stated);
                fields.lambdas(
                    found
                        .ok_or(Error::NeedsModel)?
                        .applied(self.written.item.krate(), &at),
                )
            }
            _ if self.is_in_prelude() => fields.lambdas(apply_all(logic(variant.name()), given)),
            _ if self.is_record() => {
                let mut record = Named::new();
                for (field, value) in variant.fields().iter().zip(given) {
                    record.push(&field_name(field), value);
                }
                fields.lambdas(record.into_record())
            }
            _ => {
                let constructor = Term::global(
                    &Library::Values.path(self.written.item.krate()),
                    plain_name(self.ty, variant),
                );
                fields.lambdas(apply_all(constructor, given))
            }
        };

        let own = apply_all(self.read_values(), locals(0, binders.len()));
        self.written.define(
            stated,
            Library::Contracts,
            &format!("make-{}", variant.name()),
            binders,
            fields.into_pis(own),
            body,
        );
        Ok(())
    }

    /// antt wants a recursive field to be the type itself. So this takes whatever owns it for a `Box`, and
    /// antt refuses the variant's maker if a clause sees more of that than its content.
    fn without_boxes(&self, ty: &Value<'a>) -> Result<Value<'a>, Error> {
        let mut inner = ty.clone();
        while let Some(it) = inner.as_data()
            && it.get().proof_view() == types::ProofView::Custom
            && let Some(content) = inner.arguments().values.first().cloned()
        {
            inner = content;
        }

        if self.is_self(&inner) {
            return Ok(inner.clone());
        }
        for part in self.held_types(ty) {
            if part.shape() == Shape::Built(Head::Named(self.id())) {
                return Err(Error::NeedsModel);
            }
        }
        Ok(ty.clone())
    }

    pub(crate) fn field_binders(
        &mut self,
        typed: &[(&'a Field, TypeRef<'a>)],
    ) -> Result<Named, Error> {
        let mut binders = Named::new();
        for &(field, declared) in typed.iter() {
            let ty = self.field_type(declared)?;
            binders.push(&field_name(field), self.terms.value_type(&ty)?);
        }
        Ok(binders)
    }
}

/// What a type's declaration adds to its name. It shares a module with the crate's variants, and only
/// constructors may share a name there.
pub(crate) fn declared_part(ty: ItemRef<'_>) -> &'static str {
    if name_of(ty.path()).as_str() != ty.name() {
        return "";
    }

    for other in ty.items().get().added() {
        if let ItemKind::Type(it) = other.kind()
            && it.is_enum()
            && other.path().first() == ty.krate()
            && it
                .variants()
                .iter()
                .any(|variant| variant.name() == ty.name())
        {
            return "Type";
        }
    }
    ""
}

/// A tuple struct's fields are `field-0` and so on.
pub fn field_name(field: &Field) -> String {
    let is_number = field
        .name()
        .as_bytes()
        .first()
        .is_some_and(|first| first.is_ascii_digit());
    if is_number {
        format!("field-{}", field.name())
    } else {
        String::from(field.name())
    }
}

pub(crate) fn locals(first: usize, count: usize) -> Vec<Term> {
    let mut variables = Vec::new();
    for offset in 0..count {
        variables.push(Term::Local(first.saturating_add(offset)));
    }
    variables
}

/// The type, and those of its crate that its fields lead to.
pub(crate) fn own_types_reached<'a>(ty: DataRef<'a>) -> Vec<DataRef<'a>> {
    let mut reached = vec![ty];
    let mut pending = vec![ty];
    let mut seen = BTreeSet::new();
    seen.insert(ty.id());

    while let Some(next) = pending.pop() {
        if next.get().proof_view() == types::ProofView::Custom {
            continue;
        }
        for other in types_held(next) {
            if other.item().krate() == ty.item().krate() && seen.insert(other.id()) {
                reached.push(other);
                pending.push(other);
            }
        }
    }
    reached
}

/// `reached` has to be [`own_types_reached`] of `ty`, so the last step of any way back starts in it.
pub(crate) fn is_mutually_recursive(ty: DataRef<'_>, reached: &[DataRef<'_>]) -> bool {
    for other in reached {
        if other.id() != ty.id()
            && other.get().proof_view() != types::ProofView::Custom
            && is_among(ty, &types_held(*other))
        {
            return true;
        }
    }
    false
}

/// Another crate needs these to change a public field. They are those after the last public one, and it is
/// `None` if no crate can, or no field is private.
pub fn private_field_names(ty: DataRef<'_>) -> Option<Vec<Name>> {
    let [only] = ty.get().variants() else {
        return None;
    };
    if !ty.item().is_public()
        || ty.get().proof_view() == types::ProofView::Custom
        || only.shown_count() == 0
    {
        return None;
    }

    let (mut names, mut has_private) = (Vec::new(), false);
    for (index, field) in only.fields().iter().enumerate() {
        has_private |= field.visibility() != types::Visibility::Public;
        if index >= only.shown_count() {
            names.push(Name::new(&field_name(field)));
        }
    }
    has_private.then_some(names)
}
