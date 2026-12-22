// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type whose values depend on its bounds or constants, by the member `given` of its `impl Model`.
//!
//! Its own definitions have no members, so they read a model as a function of that one, `X-OfGiven`. Each
//! mention of the type applies the function.

use super::values::locals;
use crate::data::{Data, Meaning};
use crate::names::{Library, Named, apply_all, logic};
use crate::scope::{Arguments, Sort, Value};
use crate::stating::Stated;
use crate::terms::{Selection, Terms};
use crate::traits::ghost_members;
use crate::writing::Draft;
use crate::{Error, Feature};
use antt::Term;
use types::DataRef;

pub(super) const GIVEN: &str = "given";

impl<'a> Terms<'a> {
    pub fn given_of_type(&mut self, ty: DataRef<'a>, at: &Arguments<'a>) -> Result<Term, Error> {
        let given = self.draft_given(ty, at)?;
        self.write(given)
    }

    fn draft_given(&mut self, ty: DataRef<'a>, at: &Arguments<'a>) -> Result<Draft<'a>, Error> {
        if self.lacks_members(at) {
            return Err(Error::Unsupported(Feature::HeldGiven));
        }
        let item = ty.item();
        let cited = self.draft_cite(Library::Contracts, item, "given_by", at, Selection::Values)?;
        Ok(cited.apply(self.draft_bounds(item, at)?))
    }

    pub(crate) fn draft_given_source(
        &mut self,
        ty: DataRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Draft<'a>, Error> {
        let (library, selection) = (Library::Contracts, Selection::Identity);
        let cited = self.draft_cite(library, ty.item(), "given-source", at, selection)?;
        Ok(cited.apply(self.draft_given(ty, at)?))
    }
}

impl<'w, 'a> Data<'w, 'a> {
    /// What its own reader gives.
    pub(super) fn read_values(&self) -> Term {
        self.own(if self.definition.takes_given() {
            "OfGiven"
        } else {
            "Value"
        })
    }

    /// What takes a field's own reader to that of its values, if they differ.
    pub(super) fn given_reader(&mut self, ty: &Value<'a>) -> Result<Option<Term>, Error> {
        let Some(it) = ty.as_data() else {
            return Ok(None);
        };
        if !it.get().takes_given() {
            return Ok(None);
        }
        let (at, selection) = (ty.arguments(), Selection::Types);
        let cited = self.terms.cite(Library::Contracts, it.item(), "given-read", &at, selection)?;
        Ok(Some(cited.apply(self.terms.given_of_type(it, &at)?)))
    }

    pub(super) fn define_given(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let Meaning::Model(description) = self.meaning else {
            return Ok(());
        };
        for it in ghost_members(description.syntax) {
            if let Some(ty) = it.ty {
                if self.is_recursive()
                    || self.has_levels()
                    || super::facts::lists_facts(description.syntax)
                    || self.terms.scope.slots_of(Sort::Witness).is_empty()
                        && self.terms.scope.slots_of(Sort::Const).is_empty()
                {
                    return Err(Error::Unsupported(Feature::Given));
                }
                self.define_given_types(description.snippet_over_types(ty), stated)?;
                self.define_given_by(super::member(description, GIVEN)?, stated)?;
                self.define_given_makers(stated)?;
                self.define_given_reader(stated)?;
                self.define_given_source(stated)?;
            }
        }
        Ok(())
    }

    fn define_part(&self, stated: &mut Stated, part: &str, binders: Named, ty: Term, body: Term) {
        self.written
            .define(stated, Library::Contracts, part, binders, ty, body);
    }

    /// A part at its type parameters, which are the variables from `first` on.
    fn at_types(&self, part: &str, first: usize) -> Term {
        apply_all(self.own(part), locals(first, self.type_slots().len()))
    }

    fn define_given_types(&mut self, ty: Term, stated: &mut Stated) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Types, 0)?;
        self.define_part(stated, "Given", binders, Term::Universe(0), ty);

        let binders = self.terms.bind(Selection::Types, 0)?;
        let function = Term::pi("_", self.at_types("Given", 0), self.at_types("Value", 0));
        self.define_part(stated, "OfGiven", binders, Term::Universe(0), function);
        Ok(())
    }

    fn define_given_by(&mut self, value: Term, stated: &mut Stated) -> Result<(), Error> {
        let binders = self.bounds_binders()?;
        let body = self.bounds_by_name(binders.len())?.into_lets(value);

        let (mut ty, mut variable) = (self.own("Given"), 0usize);
        for slot in self.terms.scope.slots() {
            if slot.sort == Sort::Type {
                ty = ty.apply(Term::Local(variable));
            }
            variable = variable.saturating_add(Selection::Values.has(slot.sort) as usize);
        }
        self.define_part(stated, "given_by", binders, ty, body);
        Ok(())
    }

    /// `X-given-make-V T .. given fields ..`
    fn define_given_makers(&mut self, stated: &mut Stated) -> Result<(), Error> {
        for (variant, typed) in self.ty.variants_with_fields() {
            let mut binders = self.terms.bind(Selection::Types, 0)?;
            let (given, fields) = (binders.len(), self.field_binders(&typed)?);
            binders.push("Self-given", self.at_types("Given", 0));

            let make = self.at_types(&format!("make-{}", variant.name()), 0);
            let made = apply_all(make, locals(binders.len(), fields.len()));
            let body = fields.lambdas(made.apply(Term::Local(given)));
            let ty = fields.into_pis(self.at_types("Value", 0));
            let part = format!("given-make-{}", variant.name());
            self.define_part(stated, &part, binders, ty, body);
        }
        Ok(())
    }

    /// `X-given-read T .. given read`, where `read` is its own reader.
    fn define_given_reader(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let mut binders = self.terms.bind(Selection::Types, 0)?;
        let given = binders.len();
        binders.push("Self-given", self.at_types("Given", 0));
        let read = binders.len();
        binders.push(
            "Self-read",
            logic("Reader").apply(self.at_types("OfGiven", 0)),
        );

        let value = Term::Local(read)
            .apply(Term::Local(binders.len()))
            .apply(Term::Local(given));
        let ty = logic("Reader").apply(self.at_types("Value", 0));
        self.define_part(stated, "given-read", binders, ty, Term::lambda("_", value));
        Ok(())
    }

    /// It takes what `X-source` does, and then the member.
    fn define_given_source(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let mut binders = Named::new()
            .with("the-declarations", logic("Declarations"))
            .then(self.terms.bind(Selection::Identity, 1)?);
        let given = binders.len();
        binders.push("Self-given", self.at_sources("Given"));

        let own = apply_all(self.own("source"), locals(0, given));
        let reader = self
            .at_sources("given-read")
            .apply(Term::Local(given))
            .apply(Term::project(own, "decode").apply(Term::Local(binders.len())));
        let own = apply_all(self.own("source"), locals(0, given));
        let source = Named::new()
            .with("name", Term::project(own, "name"))
            .with("Value", self.at_sources("Value"))
            .with("decode", Term::lambda("the-ends", reader))
            .into_record();
        self.define_part(stated, "given-source", binders, logic("SourceType"), source);
        Ok(())
    }

    fn at_sources(&self, part: &str) -> Term {
        let mut term = self.own(part);
        for slot in &self.type_slots() {
            term = term.apply(Term::project(self.terms.variable(slot), "Value"));
        }
        term
    }
}
