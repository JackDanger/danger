// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That two readers of a type agree on small models, if its parameters' do.

use crate::data::reading::{Agreeing, Draft, Readers, Reading, Wanted, reader_of, together};
use crate::data::values::locals;
use crate::data::{Data, Meaning, ignoring, member};
use crate::names::{Library, Named, apply_all, logic, part_name};
use crate::scope::{Form, Value};
use crate::stating::{Law, LawKind, Stated};
use crate::{Error, Feature};
use antt::{Location, Term};
use base::Name;
use drafts::Part;
use std::marker::PhantomData;

fn agreement_on<'r, 'a>(ty: &Value<'a>, both: &'r Agreeing) -> Draft<'r, 'a> {
    Draft::Wanted(Wanted::Agreement(ty.clone(), both))
}

impl<'w, 'a> Data<'w, 'a> {
    /// `X-agrees`, that the reader applies its parameters' only to parts of the model. A type can recur
    /// only through types that have this.
    pub(super) fn define_agreement(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let mut binders = self.value_binders()?;
        let mut both = Agreeing {
            limit: binders.len(),
            left: Readers::none(),
            right: Readers::none(),
        };
        binders.push("this-limit", logic("ℕ"));

        for slot in &self.type_slots() {
            both.left.parameters.push((slot.index, binders.len()));
            both.right
                .parameters
                .push((slot.index, binders.len().saturating_add(1)));
            bind_pair(
                &mut binders,
                &slot.name,
                self.terms.variable(slot),
                self.terms.variable(slot),
                both.limit,
            );
        }

        let claim = logic("AgreeBelow")
            .apply(Term::Local(both.limit))
            .apply(self.at_readers("read", &both.left))
            .apply(self.at_readers("read", &both.right));

        let is_direct = self.holds_parameters_directly()?;
        let proof = match self.meaning {
            _ if both.left.parameters.is_empty() => return Ok(()),
            Meaning::BuiltIn(_) | Meaning::Empty | Meaning::Unseen => return Ok(()),
            Meaning::Owns(description) => {
                if member(description, "agrees").is_ok() {
                    self.assume_agreement(binders.into_pis(claim), description.location(), stated);
                }
                return Ok(());
            }
            _ if !is_direct && !together::passes_agreement(self.written.summaries, self.ty) =>
                return Ok(()),
            _ if self.is_recursive() => {
                let depth = binders.len();
                both.left.own = Some(depth);
                both.right.own = Some(depth.saturating_add(1));
                together::lemma("recursively_agree")
                    .apply(Term::Local(both.limit))
                    .apply(self.at_readers("any", &both.left))
                    .apply(self.at_readers("cases", &both.left))
                    .apply(self.at_readers("cases", &both.right))
                    .apply(ignoring(3, self.variants_agree(&both, depth.saturating_add(3))?))
            }
            _ => logic("cases_agree")
                .apply(Term::Local(both.limit))
                .apply(self.at_readers("cases", &both.left))
                .apply(self.at_readers("cases", &both.right))
                .apply(self.variants_agree(&both, binders.len())?),
        };

        self.written.define(stated, Library::Contracts, "agrees", binders, claim, proof);
        Ok(())
    }

    /// No contract may depend on a proof, so `X-agrees` is the field of an instance, which the verdict supplies.
    fn assume_agreement(&self, claim: Term, location: Location, stated: &mut Stated) {
        let only_field = Named::new()
            .with("it", self.own("agrees-Type"))
            .into_fields();
        let instance = quote::cite("RattleGenerated", "Terms", "the_instance").apply(self.own(
            "agrees-Hidden",
        ));

        self.define_plain("agrees-Type", Term::Universe(1), claim, stated);
        self.define_plain(
            "agrees-Hidden",
            Term::Universe(1),
            Term::Declared(Box::new(only_field)),
            stated,
        );
        self.define_plain(
            "agrees",
            self.own("agrees-Type"),
            Term::project(instance, "it"),
            stated,
        );

        let name = Name::new(&part_name(self.written.item.path(), "agrees"));
        stated.laws.push(Law {
            subject: self.id(),
            name,
            kind: LawKind::Agrees,
            location,
        });
    }

    /// `X-reads_parts`, from which the logic's `reads_its_fields` unfolds a recursive reader.
    pub(super) fn define_equation(
        &mut self,
        cases: &str,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let (binders, readers) = self.reader_binders()?;
        let limit = binders.len();

        let mut both = Agreeing {
            limit,
            left: readers.clone(),
            right: readers,
        };
        both.left.own = Some(limit.saturating_add(1));
        both.right.own = Some(limit.saturating_add(2));

        let proof = ignoring(4, self.variants_agree(&both, limit.saturating_add(4))?);

        let claim = self
            .reading_parts()
            .apply(self.at_readers(cases, &both.left));
        self.written.define(
            stated,
            Library::Contracts,
            "reads_parts",
            binders,
            claim,
            proof,
        );
        Ok(())
    }

    fn variants_agree(&mut self, both: &Agreeing, depth: usize) -> Result<Term, Error> {
        let mut all = None;
        for (variant, fields) in self.ty.variants().into_iter().rev() {
            let mut proof = logic("same_reader")
                .apply(Term::Local(both.limit))
                .apply(self.making(variant, depth));
            for field in fields.iter().rev() {
                let ty = self.field_type(*field)?;
                proof = logic("fields_agree")
                    .apply(self.agreement(&ty, both)?)
                    .apply(Term::lambda("_", proof));
            }

            all = Some(match all {
                Some(later) => Term::pair(proof, later),
                None => proof,
            });
        }
        all.ok_or(Error::Unsupported(Feature::OtherType))
    }

    fn agreement(&mut self, ty: &Value<'a>, both: &Agreeing) -> Result<Term, Error> {
        drafts::write(&mut Reading(self, PhantomData), agreement_on(ty, both))
    }

    pub(super) fn draft_agreement<'r>(
        &mut self,
        ty: &Value<'a>,
        both: &'r Agreeing,
    ) -> Result<Draft<'r, 'a>, Error> {
        if !self.differs(ty, both) {
            return Ok(
                logic("same_reader")
                    .draft()
                    .apply(Term::Local(both.limit))
                    .apply(reader_of(ty, &both.left)),
            );
        }
        if let Some(right) = self.variable_for(ty, &both.right) {
            return Ok(
                self.at_member(ty, Term::Local(right.saturating_add(1)))
                    .draft(),
            );
        }

        if let (Some(it), Some(left), Some(right)) = (ty.as_data(), both.left.own, both.right.own)
            && self.is_between(ty)
        {
            let cases = |own: usize| {
                self.over(it, "layer-cases", &both.left)
                    .apply(Term::Local(own))
            };
            let law = apply_all(
                self.over(it, "reads_parts", &both.left),
                locals(both.limit, 4),
            );
            let parts = vec![Term::Local(both.limit), cases(left), cases(right), law];
            return Ok(apply_all(logic("cases_agree"), parts).draft());
        }
        if let Form::Array(element, _) = ty.form() {
            return Ok(
                together::lemma("lists_agree")
                    .draft()
                    .apply(agreement_on(element, both)),
            );
        }
        if let (Form::Tuple(_), [left, right]) = (ty.form(), ty.arguments().values.as_slice()) {
            return Ok(
                logic("pairs_agree")
                    .draft()
                    .apply(agreement_on(left, both))
                    .apply(agreement_on(right, both)),
            );
        }

        if ty.as_data().is_some_and(|it| it.get().takes_given()) {
            return Err(Error::Unsupported(Feature::Given));
        }
        let mut proof = self
            .cite_with_values(ty, "agrees")?
            .apply(Term::Local(both.limit))
            .draft();
        for argument in self.type_arguments(ty)? {
            proof = proof
                .apply(reader_of(&argument, &both.left))
                .apply(reader_of(&argument, &both.right))
                .apply(agreement_on(&argument, both));
        }
        Ok(proof)
    }

    pub(super) fn differs(&self, ty: &Value<'a>, both: &Agreeing) -> bool {
        for part in &self.held_types(ty) {
            if self.variable_for(part, &both.left) != self.variable_for(part, &both.right)
                || both.left.own.is_some() && self.is_between(part)
            {
                return true;
            }
        }
        false
    }

    /// Whether each field is a type parameter, or has no parts.
    fn holds_parameters_directly(&mut self) -> Result<bool, Error> {
        for (_, fields) in self.ty.variants() {
            for field in fields {
                let ty = self.field_type(field)?;
                if !ty.arguments().values.is_empty() {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

/// Binds two readers of one type, and that they agree.
fn bind_pair(binders: &mut Named, name: &str, left: Term, right: Term, limit: usize) {
    let first = binders.len();
    binders.push(&format!("{name}-read"), logic("Reader").apply(left));
    binders.push(&format!("{name}-read-again"), logic("Reader").apply(right));
    binders.push(
        &format!("{name}-agrees"),
        apply_all(
            logic("AgreeBelow").apply(Term::Local(limit)),
            locals(first, 2),
        ),
    );
}
