// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `Drop` that the language gives references, tuples and arrays, and a function pointer's `Fn`.

use crate::names::logic;
use crate::scope::{Arguments, Form, Level, Shape, Value};
use crate::terms::Terms;
use crate::writing::{Draft, Wanted, draft, draft_list, members, value_type, value_types};
use crate::{Error, Feature};
use base::ItemId;
use types::{Access, Head, LangItem, TraitRef};

impl<'a> Terms<'a> {
    /// The ids and arguments are those of `lower`'s `built_in.rt`.
    pub(crate) fn draft_built_in_concrete(
        &mut self,
        witness: &Value<'a>,
    ) -> Result<Draft<'a>, Error> {
        if let Some((of, function)) = self.built_in_call(witness) {
            let signature = function.arguments();
            let id = signature
                .values
                .iter()
                .skip(1)
                .fold(of.id().child("{pointer}"), |id, _| id.child("_"));
            return Ok(self.draft_witness_of(id, &signature));
        }

        if matches!(witness.shape(), Shape::Built(Head::DynTable)) {
            let parts = witness.arguments();
            return Ok(self.draft_witness_of(crate::bundle_id(parts.values.len()), &parts));
        }

        let (ty, inner) = self.built_in_drop(witness)?;
        let mut arguments = ty.arguments();
        if let Some(of) = witness.as_built_in() {
            let head = match ty.shape() {
                Shape::Built(head) if !is_by_copy(witness) => head,
                _ => Head::Parameter(0),
            };
            let parts = witness.arguments();
            if let Some((id, values)) = of.library_impl(&parts.values, head, &arguments.values) {
                arguments.values = values;
                return Ok(self.draft_witness_of(id, &arguments));
            }
        }

        let id = match ty.shape() {
            Shape::Built(Head::Tuple) => arguments
                .values
                .iter()
                .fold(ItemId::root("{drop tuple}"), |id, _| id.child("_")),
            Shape::Built(Head::Array) => ItemId::root("{drop array}"),
            Shape::Built(Head::Reference(Access::Owning | Access::OwningPinned)) => ItemId::root(
                "{drop owner}",
            ),
            _ => {
                arguments.values = vec![ty];
                ItemId::root("{drop nothing}")
            }
        };

        arguments.values.extend_from_slice(&inner);
        Ok(self.draft_witness_of(id, &arguments))
    }

    /// A whole value's drop shows and keeps all that its parts' do.
    pub(crate) fn draft_built_in_members(&self, witness: &Value<'a>) -> Result<Draft<'a>, Error> {
        if let Some((of, function)) = self.built_in_call(witness) {
            return self.draft_pointer_as_closure(of, &function);
        }

        let mut members = vec![(String::from("dropped"), dropped(witness))];
        for name in ["drop-total_if", "drop-allows"] {
            members.push((String::from(name), dropping(witness).project(name)));
        }
        members.push((String::from("is-large"), draft(logic("large"))));
        Ok(Draft::record(members))
    }

    pub(crate) fn draft_dropping(&self, witness: &Value<'a>) -> Result<Draft<'a>, Error> {
        if !matches!(witness.shape(), Shape::Built(Head::BuiltIn(_))) {
            let mut term = draft(logic("dropping"));
            for name in ["drop-total_if", "drop-allows"] {
                term = term.apply(members(witness).project(name));
            }
            return Ok(term);
        }

        let (ty, inner) = self.built_in_drop(witness)?;
        Ok(match (ty.form(), inner.as_slice()) {
            (Form::Reference(Access::Unique, _), _) => draft(logic("dropping_nothing")).apply(
                value_type(&ty),
            ),
            (Form::Array(..), [element]) => draft(logic("dropping_each")).apply(dropping(element)),
            (_, [earlier @ .., last]) => {
                let mut all = dropping(last);
                for part in earlier.iter().rev() {
                    all = all.pass_to(draft(logic("dropping_both")).apply(dropping(part)));
                }
                if inner.len() <= 2 {
                    return Ok(all);
                }

                let types = draft_list(value_types(&ty.arguments().values, None));
                all.pass_to(draft(logic("dropping_as")).apply(draft(logic("nest")).apply(types)))
            }
            _ => draft(logic("dropping_nothing")).apply(value_type(&ty)),
        })
    }

    pub(crate) fn draft_dropped(&self, witness: &Value<'a>) -> Result<Draft<'a>, Error> {
        if !matches!(witness.shape(), Shape::Built(Head::BuiltIn(_))) {
            return Ok(members(witness).project("dropped"));
        }

        let (ty, inner) = self.built_in_drop(witness)?;
        Ok(match (ty.form(), inner.as_slice()) {
            (Form::Reference(Access::Unique, _), _) => draft(logic("EndsAsItIs")),
            (Form::Array(..), [element]) => draft(logic("Each")).apply(dropped(element)),
            (_, [earlier @ .., last]) => {
                let mut all = dropped(last);
                for part in earlier.iter().rev() {
                    all = all.pass_to(draft(logic("OfBoth")).apply(dropped(part)));
                }
                if inner.len() <= 2 {
                    return Ok(all);
                }

                let types = draft_list(value_types(&ty.arguments().values, None));
                all.pass_to(draft(logic("SeenAs")).apply(draft(logic("nest")).apply(types)))
            }
            _ => draft(logic("ShowsNothing")),
        })
    }

    /// The trait and the function type.
    fn built_in_call(&self, witness: &Value<'a>) -> Option<(TraitRef<'a>, Value<'a>)> {
        let Form::BuiltIn(of, function) = witness.form() else {
            return None;
        };
        if is_callable(*of) {
            Some((*of, function.clone()))
        } else {
            None
        }
    }

    /// The type, and its parts' witnesses.
    fn built_in_drop(&self, witness: &Value<'a>) -> Result<(Value<'a>, Vec<Value<'a>>), Error> {
        let is_drop = witness
            .as_built_in()
            .is_some_and(|of| of.item().lang() == Some(LangItem::Drop));
        let Arguments { values, .. } = witness.arguments();

        match values.as_slice() {
            [ty, inner @ ..] if is_drop => match ty.shape() {
                Shape::Built(Head::Tuple | Head::Array | Head::Reference(_))
                    if !is_by_copy(witness) => Ok((ty.clone(), inner.to_vec())),
                // Any other has only the witness that it is `Copy`.
                _ => Ok((ty.clone(), Vec::new())),
            },
            _ => Err(Error::Unsupported(Feature::BuiltInWitness)),
        }
    }
}

/// A parameter that is dropped by `Copy` stays so at an aggregate.
fn is_by_copy(witness: &Value<'_>) -> bool {
    match witness.arguments().values.as_slice() {
        [_, by] if let Form::Assumed(of) | Form::BuiltIn(of, _) = by.form() => {
            of.item().lang() == Some(LangItem::Copy)
        }
        _ => false,
    }
}

/// Those of the `Drop` among a `dyn`'s bounds.
pub fn listed_drop_levels(object: &Value<'_>) -> Vec<Level> {
    for bound in object.others() {
        if matches!(bound.as_bound(), Some((of, _)) if of.item().lang() == Some(LangItem::Drop)) {
            return bound.levels().to_vec();
        }
    }
    Vec::new()
}

/// Whether it is one of the traits that a closure has.
pub fn is_callable(of: TraitRef<'_>) -> bool {
    matches!(
        of.item().lang(),
        Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce)
    )
}

/// The logic's `Dropping`, for any witness of `Drop`.
fn dropping<'a>(witness: &Value<'a>) -> Draft<'a> {
    Draft::Wanted(Wanted::Dropping(witness.clone()))
}

fn dropped<'a>(witness: &Value<'a>) -> Draft<'a> {
    Draft::Wanted(Wanted::Dropped(witness.clone()))
}
