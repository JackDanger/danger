// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derived `Default`'s `is_default`, in the words of core's `specs/Derive/Defaults.antt`.
//!
//! The method is proved to ensure it, but would also ensure anything weaker. So a clause that
//! cites it trusts this.

use crate::data::clones::relates_fields;
use crate::data::derived::cycles::recurs;
use crate::data::derived::{deriving_module, find_impl, part_of_tuple};
use crate::data::values::field_name;
use crate::data::built_in;
use crate::names::{Library, Named};
use crate::scope::{Shape, Value};
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms};
use crate::{Error, Feature, Summaries, if_stated};
use antt::Term;
use base::{ItemPath, Name};
use types::{DataRef, Field, Head, ProofView, TraitImplRef, TraitRef, Variant};

/// How a derived `is_default` speaks of the fields.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub enum DefaultSays {
    Nothing,
    /// A record with each field's `is_default`.
    OfFields,
    /// Some values, that the whole is made of them, and then that record.
    OfParts,
}

/// A model keeps private fields out of the crate's contracts.
pub fn default_says(summaries: &Summaries, ty: DataRef<'_>, has_model: bool) -> DefaultSays {
    let definition = ty.get();
    if definition.variants().is_empty()
        || definition.proof_view() == ProofView::Custom
        || definition.takes_given()
        || built_in(ty.item().lang()).is_some()
        || summaries.is_unseen(ty.id())
        || has_model && has_private_field(ty)
    {
        DefaultSays::Nothing
    } else if !definition.is_enum() && relates_fields(ty, has_model) {
        DefaultSays::OfFields
    } else {
        DefaultSays::OfParts
    }
}

fn has_private_field(ty: DataRef<'_>) -> bool {
    for variant in ty.get().variants() {
        for field in variant.fields() {
            if !field.is_public() {
                return true;
            }
        }
    }
    false
}

/// Whether the derived method makes this one.
pub fn is_default_variant(ty: DataRef<'_>, variant: &Variant) -> bool {
    !ty.get().is_enum() || variant.is_default()
}

#[derive(Drop)]
struct Defaulting<'w, 'a> {
    written: &'w Written<'a>,
    terms: Terms<'a>,
    of: TraitRef<'a>,
    module: ItemPath,
    ty: DataRef<'a>,
    /// The type, at the impl's parameters.
    whole: Value<'a>,
}

#[derive(Drop)]
struct Part<'a> {
    field: &'a Field,
    ty: Value<'a>,
    /// There is none if the field's impl is unknown, or leads back to this one.
    witness: Option<Value<'a>>,
}

/// Defines `derived`, and for the method's proof `default-steps`.
pub(crate) fn define_default<'a>(
    written: &Written<'a>,
    it: TraitImplRef<'a>,
    stated: &mut Stated,
) -> Result<(), Error> {
    let (of, mut terms) = (it.bound.of, Terms::new(written.item)?);
    let own = terms.scope.own();
    let whole = terms.scope.evaluate(it.bound.subject, &own)?;
    let Some(ty) = whole.as_data() else {
        return define_tuple_default(written, terms, of, &whole, stated);
    };
    let says = default_says(written.summaries, ty, stated.described.contains(&ty.id()));

    let mut defaulting = Defaulting {
        written,
        terms,
        of,
        module: deriving_module(of).child("Defaults"),
        ty,
        whole,
    };
    let mut is_default = defaulting.of_self("Anything")?;
    for (variant, fields) in ty.variants_with_fields() {
        if says != DefaultSays::Nothing && is_default_variant(ty, variant) {
            let mut parts = Vec::new();
            for (field, declared) in &fields {
                let at = defaulting.whole.arguments();
                let field_ty = defaulting.terms.scope.evaluate(*declared, &at)?;
                parts.push(defaulting.part(*field, field_ty)?);
            }
            let claim = if says == DefaultSays::OfFields {
                defaulting.of_fields(&parts)?
            } else {
                defaulting.of_parts(variant, &parts)?
            };
            is_default = Term::lambda("this-value", claim);
            defaulting.define_steps(&parts, stated)?;
        }
    }

    let members = Named::new().with("is_default", is_default).into_record();
    let record = defaulting.of_self("Derived")?;
    defaulting.define("derived", record, members, stated)
}

/// A product, like that of the short tuples' written impls.
fn define_tuple_default<'a>(
    written: &Written<'a>,
    mut terms: Terms<'a>,
    of: TraitRef<'a>,
    whole: &Value<'a>,
    stated: &mut Stated,
) -> Result<(), Error> {
    let fields = whole.arguments().values;
    let (module, mut each) = (deriving_module(of).child("Defaults"), Vec::new());
    for (index, field) in fields.iter().enumerate() {
        let witness = find_impl(&mut terms.scope, of, field)?;
        let is_default = Term::project(terms.members(&witness)?, "is_default");
        each.push(is_default.apply(part_of_tuple("this-value", index, fields.len())));
    }

    let (Shape::Built(Head::Tuple), Some(mut all)) = (whole.shape(), each.pop()) else {
        return Err(Error::Unsupported(Feature::DeriveOnType));
    };
    while let Some(earlier) = each.pop() {
        all = Term::global(&module, "And").apply(earlier).apply(all);
    }
    written.define(
        stated,
        Library::Contracts,
        "derived",
        terms.bind(Selection::Plain, 0)?,
        Term::global(&module, "Derived").apply(terms.value_type(whole)?),
        Named::new()
            .with("is_default", Term::lambda("this-value", all))
            .into_record(),
    );
    Ok(())
}

impl<'w, 'a> Defaulting<'w, 'a> {
    fn part(&mut self, field: &'a Field, ty: Value<'a>) -> Result<Part<'a>, Error> {
        let mut witness = None;
        if let Some(found) = if_stated(find_impl(&mut self.terms.scope, self.of, &ty))?
            && !recurs(&mut self.terms.scope, &found, self.of, self.ty)?
            && if_stated(self.terms.members(&found))?.is_some()
        {
            witness = Some(found);
        }
        Ok(Part { field, ty, witness })
    }

    // ---- What the impl says

    fn of_fields(&mut self, parts: &[Part<'a>]) -> Result<Term, Error> {
        let mut each = Named::new();
        for it in parts {
            let name = field_name(it.field);
            let value = Term::project(variable("this-value"), &name);
            each.push(&name, self.said_of(it)?.apply(value));
        }
        Ok(Term::RecordType(Box::new(each.into_fields())))
    }

    /// With no fields, it is just the equation.
    fn of_parts(&mut self, variant: &Variant, parts: &[Part<'a>]) -> Result<Term, Error> {
        let (name, at) = (format!("make-{}", variant.name()), self.whole.arguments());
        let mut made = self.terms.cite(
            Library::Contracts,
            self.ty.item(),
            &name,
            &at,
            Selection::Types,
        )?;

        let (mut values, mut each) = (Named::new(), Named::new());
        for it in parts {
            let value = format!("value-{}", it.field.position());
            made = made.apply(variable(&value));
            each.push(
                &field_name(it.field),
                self.said_of(it)?.apply(variable(&value)),
            );
            values.push(&value, self.terms.value_type(&it.ty)?);
        }

        let is = self.word("Equal").apply(made).apply(variable("this-value"));
        if parts.is_empty() {
            return Ok(is);
        }
        let all = Term::RecordType(Box::new(each.into_fields()));
        Ok(values.into_sigmas(self.word("And").apply(is).apply(all)))
    }

    fn said_of(&mut self, it: &Part<'a>) -> Result<Term, Error> {
        Ok(match &it.witness {
            Some(witness) => Term::project(self.terms.members(witness)?, "is_default"),
            None => self.word("Anything").apply(self.terms.value_type(&it.ty)?),
        })
    }

    // ---- What the method's proof cites

    fn define_steps(&mut self, parts: &[Part<'a>], stated: &mut Stated) -> Result<(), Error> {
        if parts.is_empty() {
            return Ok(());
        }

        let (mut types, mut steps) = (Named::new(), Named::new());
        for it in parts {
            let (name, values) = (field_name(it.field), self.terms.value_type(&it.ty)?);
            if it.witness.is_some() {
                let ty = self.word("Step").apply(values).apply(self.said_of(it)?);
                types.push(&name, ty);
                steps.push(&name, self.word("step"));
            } else {
                types.push(&name, self.word("Skip").apply(values));
                steps.push(&name, self.word("skip"));
            }
        }
        let ty = Term::RecordType(Box::new(types.into_fields()));
        self.define("default-steps", ty, steps.into_record(), stated)
    }

    // ---- Terms

    fn word(&self, name: &str) -> Term {
        Term::global(&self.module, name)
    }

    fn of_self(&mut self, name: &str) -> Result<Term, Error> {
        let values = self.terms.value_type(&self.whole)?;
        Ok(self.word(name).apply(values))
    }

    fn define(
        &mut self,
        part: &str,
        ty: Term,
        body: Term,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        self.written
            .define(stated, Library::Contracts, part, binders, ty, body);
        Ok(())
    }
}

fn variable(name: &str) -> Term {
    Term::Variable(Name::new(name))
}
