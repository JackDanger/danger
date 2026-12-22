// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types whose values aren't records of their fields: recursive ones, and those with an `impl Model`.
//!
//! Such a struct is opened like an enum with one variant. A recursive type's decoder doesn't compute, so
//! each use of it cites an equation. An unseen type's value is its whole model, so goals don't relate it to its
//! fields.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::Place;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::{Instance, Type, with_all_parts};
use crate::terms::naming::cite_type;
use types::{FAMILY_TYPE, HeadRef, Parameter, ProofView};

impl<'a> Builder<'a> {
    /// This includes recurring through other types.
    pub(crate) fn is_recursive(&self, head: HeadRef<'a>) -> bool {
        matches!(head, HeadRef::Named(it) if self.plan.is_recursive_type(it.id()))
    }

    pub(crate) fn has_recursive_reader(&self, head: HeadRef<'a>) -> bool {
        let HeadRef::Named(it) = &head else {
            return false;
        };
        statements::has_recursive_reader(self.plan.summaries(), *it)
    }

    pub(crate) fn is_unseen(&self, head: HeadRef<'a>) -> bool {
        matches!(head, HeadRef::Named(it) if self.plan.summaries().is_unseen(it.id()))
    }

    pub(crate) fn has_model(&self, head: HeadRef<'a>) -> bool {
        matches!(
            head,
            HeadRef::Named(it) if self.seen(it).get().proof_view() == ProofView::Modeled
                && self.plan.has_model(it.id())
        )
    }

    /// Whether its values aren't records of its fields.
    pub(crate) fn has_constructors(&self, head: HeadRef<'a>) -> bool {
        matches!(self.definition(head), Some(it) if it.is_enum())
            || self.has_model(head)
            || self.is_recursive(head)
    }

    // Opening

    pub(crate) fn hides_fields(&self, place: Place<'a>) -> bool {
        let head = self.named_at(place);
        let is_enum = matches!(self.definition(head), Some(it) if it.is_enum());
        self.variant_count(place) == 1 && (is_enum || self.has_constructors(head))
    }

    /// The outermost such struct that the place is in, or else the place.
    pub(crate) fn as_goals_see(&self, place: Place<'a>) -> Place<'a> {
        let (mut outermost, mut next) = (place, place);
        while let Some((parent, _)) = self.function.places().split(next) {
            if self.hides_fields(parent) {
                outermost = parent;
            }
            next = parent;
        }
        outermost
    }

    /// Whether it is such a struct, and goals don't have its fields yet.
    pub(crate) fn needs_opening(&self, place: Place<'a>) -> bool {
        self.state.variant_at(place).is_none() && self.hides_fields(place)
    }

    pub(crate) fn open(&mut self, place: Place<'a>) -> Result<(), Unsupported> {
        if self.is_pinned_place(place) {
            return self.open_pinned(place);
        }
        let ty = self.type_of(place);
        self.note_opened(&ty);
        let (number, found) = (self.type_number(&ty), self.locate(place, 0, false)?);
        self.step("recall_shape", &[self.exprs.number(number), found]);
        self.learn_fields(place);
        self.note_field_facts(place)
    }

    /// The last step gave its model's shape.
    pub(crate) fn learn_fields(&mut self, place: Place<'a>) {
        let is_built = self.assume("is_built");
        self.learn_variant(
            &format!("fields_of-{}", self.place_name(place)),
            place,
            0,
            self.exprs.field(is_built, "1"),
        );
    }

    // Equations

    /// That a value is this variant of these fields. For an unseen type, it says only `whole ≡ whole`.
    pub(crate) fn is_made_of(
        &self,
        ty: &Type<'a>,
        whole: Typed<'a>,
        variant: u32,
        fields: &[Typed<'a>],
    ) -> Typed<'a> {
        let made = if self.is_unseen(ty.named) {
            whole
        } else {
            Typed::apply(self.exprs, self.constructor(ty, variant), fields)
        };
        self.equation(self.value_type(ty), whole, made)
    }

    /// Proves `is_made_of` for what a model decodes to. `fact` says that the model is a variant and its fields.
    pub(crate) fn decodes_to_fields(
        &self,
        ty: &Type<'a>,
        model: Expr<'a>,
        fact: Expr<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        if self.is_unseen(ty.named) {
            return x.call("refl_at", &[self.decode(ty, model)]);
        }
        if !self.has_recursive_reader(ty.named) {
            return x.along(self.decode(ty, x.on(fact)));
        }
        x.apply(self.about_reader("read_opened", ty), &[model, fact])
    }

    /// A variant's value. `models` is the list of its fields' models.
    pub(crate) fn variant_of(
        &mut self,
        ty: &Type<'a>,
        variant: u32,
        models: Expr<'a>,
        fields: &[Typed<'a>],
    ) -> Typed<'a> {
        let x = self.exprs;
        if self.is_unseen(ty.named) {
            let model = x.call("pair", &[x.call("number", &[x.number(variant)]), models]);
            let entry = self.begin_entry("this-unseen");
            return self.add_unknown(entry, "", ty, model).typed;
        }

        let built = Typed::apply(x, self.constructor(ty, variant), fields);
        if !self.has_recursive_reader(ty.named) {
            return built;
        }

        let equation = x.apply(
            self.about_reader("read_built", ty),
            &[x.number(variant), models, built.term, x.along(built.path)],
        );
        Typed {
            term: built.term,
            path: x.on(equation),
        }
    }

    /// One of its definitions that takes what its reader does.
    pub(crate) fn with_readers(&self, part: &str, ty: &Type<'a>) -> Expr<'a> {
        let (x, Ok(data)) = (self.exprs, self.data(ty)) else {
            return self.unstated();
        };

        let (item, mut arguments, mut readers) = (
            self.seen(data).item(),
            vec![x.the("declarations")],
            vec![x.ends()],
        );
        for (index, argument) in ty.parts.iter().enumerate() {
            if matches!(
                item.generics().parameters().get(index),
                Some(Parameter::Type(_))
            ) {
                arguments.push(self.value_type(argument));
                readers.push(self.reader(argument));
            }
        }

        let mut all = ty.parts.clone();
        for part in &self.seen(data).inner_parts() {
            let owner = self.argument_at(&all, count(part.owner));
            let inner = self.inner_part_of(ty, &owner, part);
            if part.of.is_none() {
                arguments.push(self.value_type(&inner));
                readers.push(self.reader(&inner));
            }
            all.push(inner);
        }
        arguments.extend_from_slice(&readers);

        x.apply(
            self.import(&cite_type(data, part, &ty.decided_levels()), &[]),
            &arguments,
        )
    }

    /// One of a named type's inner parts, from the witness that has it.
    pub(crate) fn inner_part_of(
        &self,
        ty: &Type<'a>,
        owner: &Type<'a>,
        part: &types::InnerPart<'_>,
    ) -> Type<'a> {
        let Some(index) = part.lifetime else {
            return self.part_of_witness(owner, part.index);
        };

        let lifetime = self.lifetime_at(&ty.lifetimes, index as usize);
        let family = Instance::applied(owner, part.index, &[lifetime], &[]);
        self.part_of_witness(&family, FAMILY_TYPE)
    }

    fn about_reader(&self, lemma: &str, ty: &Type<'a>) -> Expr<'a> {
        self.exprs.call(lemma, &[self.reader(ty), self.with_readers("unfolds", ty)])
    }
}
