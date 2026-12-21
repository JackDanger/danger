// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That a future keeps to its rule for `Send`.

use super::Items;
use crate::Unsupported;
use crate::builder::Builder;
use crate::terms::expr::Expr;
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use std::collections::BTreeSet;
use types::{Access, DataRef, Head, HeadRef, LangItem, Scalar};

#[derive(Default, Drop)]
pub(crate) struct Sending<'a> {
    /// The type of each variable that is kept at an `await`.
    pub(super) held: Vec<Type<'a>>,
    /// The rows that are shown to be `Send`, and those that are shown to be `Sync`.
    sends: Vec<(u32, Type<'a>)>,
    syncs: Vec<(u32, Type<'a>)>,
    /// While those are shown, what the rule asks: whether it is `Sync`, and of which name.
    asked: Vec<(bool, Expr<'a>)>,
    /// The type checker hasn't vouched for the markers that are being tried.
    is_trying: bool,
}

impl<'a> Builder<'a> {
    /// The types that a future's rule may ask about, at these arguments.
    pub(crate) fn future_types(
        &mut self,
        future: DataRef<'a>,
        arguments: &[Type<'a>],
    ) -> Result<Vec<Type<'a>>, Unsupported> {
        let mut all = Vec::new();
        for slot in &self.stated(statements::type_slots(future))? {
            let (first, parts) = self.found(slot.path.split_first(), Flaw::NoArgument)?;
            let mut ty = self.found(arguments.get(*first as usize).cloned(), Flaw::NoArgument)?;
            for &index in parts {
                ty = self.part_of_witness(&ty, index);
            }
            all.push(if parts.is_empty() {
                ty
            } else {
                self.normalized_part(&ty)
            });
        }
        Ok(all)
    }

    pub(crate) fn may_lack_marker(&self, is_sync: bool, object: &Type<'a>) -> bool {
        let marker = self.plan.items().lang(if is_sync {
            LangItem::Sync
        } else {
            LangItem::Send
        });
        for bound in &object.parts {
            if matches!(bound.head, Head::Bound { trait_id, .. } if Some(trait_id) == marker) {
                return false;
            }
        }
        self.polling.sending.is_trying
    }

    /// The proof of a marker that the function's own rule asks for.
    pub(crate) fn asked_by_own_rule(&self, is_sync: bool, ty: &Type<'a>) -> Option<Expr<'a>> {
        let (x, mut rest) = (self.exprs, self.exprs.the("met"));
        for &asked in &self.polling.sending.asked {
            if asked == (is_sync, self.type_name(ty)) {
                return Some(x.field(rest, "0"));
            }
            rest = x.field(rest, "1");
        }
        None
    }

    fn own_asks(&self, future: DataRef<'a>) -> Option<Expr<'a>> {
        let needs = statements::future_needs(self.plan.summaries(), future.id())?;
        Some(self.import(&statements::logic("future_asks").apply(needs), &[]))
    }

    /// The field `earns` of what the future hides, if it has a rule.
    pub(super) fn earns(
        &self,
        future: DataRef<'a>,
        lemma: &'static str,
        arguments: &[Expr<'a>],
    ) -> Option<(&'static str, Expr<'a>)> {
        let (x, id) = (
            self.exprs,
            self.import(&statements::instance_id(future.item()), &[]),
        );
        Some((
            "earns",
            x.apply(x.call(lemma, &[id, self.own_asks(future)?]), arguments),
        ))
    }

    fn assume_own_rule(&mut self, future: DataRef<'a>) -> Result<(), Unsupported> {
        let types = self.future_types(future, &self.itself().arguments)?;
        let asks = statements::marker_asks(self.plan.summaries(), future, false);
        for (position, is_sync) in asks.unwrap_or_default() {
            let name = self.type_name(self.found(types.get(position), Flaw::NoArgument)?);
            self.polling.sending.asked.push((is_sync, name));
        }
        Ok(())
    }

    /// The field `sending` of its derivation. Call this once the table of types is complete.
    pub(super) fn choose_sent_types(&mut self, items: &Items<'a>) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        if self.own_asks(items.ty).is_none() {
            return Ok(x.library("none"));
        }

        let (mut held, mut shared) = (self.polling.sending.held.clone(), Vec::new());
        for variable in self.function.parameters() {
            held.push(self.variable_type(variable, &[]));
        }
        // A variable's drop flags are kept with it.
        if !self.function.flagged().is_empty() {
            held.push(self.scalar_type(Scalar::Bool));
        }
        for row in &self.tables.types {
            if let Form::Reference(Access::Shared, it)
            | Form::Slice {
                is_mut: false,
                elements: it,
            }
            | Form::Object {
                is_mut: false,
                object: it,
            } = row.general.form()
            {
                shared.push(it.target.clone());
            } else if let Form::Array { .. } | Form::Slice { .. } | Form::Object { .. } = row
                .general
                .form()
            {
                shared.push(row.general.clone());
            }
        }

        let (held, shared) = (self.rows_within(held), self.rows_within(shared));
        self.assume_own_rule(items.ty)?;
        self.polling.sending.is_trying = true;
        for row in &self.tables.types.clone() {
            // A pinned variable has a second row for its type. A moved one needn't be `Send`.
            let (number, ty) = (self.type_number(&row.general), &row.general);
            if held.contains(&number)
                && row.private_field.is_none()
                && self.is_marked(false, ty).is_ok()
            {
                self.polling.sending.sends.push((row.number, ty.clone()));
                if shared.contains(&number) && self.is_marked(true, ty).is_ok() {
                    self.polling.sending.syncs.push((row.number, ty.clone()));
                }
            }
        }
        self.polling.sending.is_trying = false;
        self.polling.sending.asked.clear();

        let id = self.import(&statements::instance_id(items.ty.item()), &[]);
        let (sends, syncs) = (
            self.numbers_of(&self.polling.sending.sends),
            self.numbers_of(&self.polling.sending.syncs),
        );
        Ok(x.call(
            "some",
            &[x.value(&[("id", id), ("sends", sends), ("syncs", syncs)])],
        ))
    }

    fn numbers_of(&self, rows: &[(u32, Type<'a>)]) -> Expr<'a> {
        let mut numbers = Vec::new();
        for (number, _) in rows {
            numbers.push(self.exprs.number(*number));
        }
        self.exprs.list(&numbers)
    }

    /// The numbers of these types, and of each part that the checker may take them apart into.
    fn rows_within(&mut self, mut pending: Vec<Type<'a>>) -> BTreeSet<u32> {
        let mut found = BTreeSet::new();
        while let Some(ty) = pending.pop() {
            if !found.insert(self.type_number(&ty)) {
                continue;
            }
            match ty.form() {
                Form::Reference(Access::Unique | Access::Pinned, it)
                | Form::Slice {
                    is_mut: true,
                    elements: it,
                }
                | Form::Object {
                    is_mut: true,
                    object: it,
                }
                | Form::PinnedObject(it) => pending.push(it.target.clone()),
                Form::Array { element, .. } => pending.push(element.clone()),
                _ => pending.append(&mut self.opened_fields(&ty)),
            }
        }
        found
    }

    fn opened_fields(&mut self, ty: &Type<'a>) -> Vec<Type<'a>> {
        if !self.row(ty).is_opened {
            return Vec::new();
        }
        let HeadRef::Named(data) = ty.named else {
            return ty.parts.clone();
        };

        let mut all = Vec::new();
        for mut fields in self.declared_fields(data, ty) {
            all.append(&mut fields);
        }
        all
    }

    /// The field `sends` of a certificate.
    pub(super) fn keeps_to_rule(&mut self, future: DataRef<'a>) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let (entry, function, computes) = (x.the("entry"), self.own_future(), x.refl());
        let Some(asks) = self.own_asks(future) else {
            return Ok(x.call("stays_here", &[entry, function, computes]));
        };

        self.assume_own_rule(future)?;
        let sends = self.each_marked(false, &self.polling.sending.sends.clone())?;
        let syncs = self.each_marked(true, &self.polling.sending.syncs.clone())?;
        self.polling.sending.asked.clear();

        let shown = x.function(&["met", "regions"], x.pair(sends, syncs));
        Ok(x.call(
            "sent_by_rule",
            &[entry, function, asks, computes, computes, computes, shown],
        ))
    }

    fn each_marked(
        &mut self,
        is_sync: bool,
        rows: &[(u32, Type<'a>)],
    ) -> Result<Expr<'a>, Unsupported> {
        let mut proofs = Vec::new();
        for (_, ty) in rows {
            proofs.push(self.is_marked(is_sync, ty)?);
        }
        Ok(self.exprs.nested(&proofs, self.exprs.unit()))
    }
}
