// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async fn` that calls itself.
//!
//! A future's name usually carries that of each type in its body, which here would include its own. So this
//! one's has only its generics, and its definition works out the rest from them.
//!
//! Its *outline* is all that it hides but that definition. The proof is stated at the outline, so the definition
//! can be made from the proof.

use super::Items;
use crate::builder::Builder;
use crate::terms::expr::{Braces, Expr, Node, count};
use crate::{Definition, Role, Unsupported};
use goals::Use;
use statements::{Slot, Sort};

#[derive(Clone, Copy)]
pub(super) struct Outline<'a> {
    ty: Expr<'a>,
    body: Expr<'a>,
    /// The future's `Name`, from its generics.
    written: Expr<'a>,
    /// Its `AsyncFunction`, from the declarations and that name.
    function: Expr<'a>,
}

impl<'a> Builder<'a> {
    /// In `poll`'s scope. The callee that gives one may be a closure.
    pub(super) fn uses_own_future(&self, items: &Items<'a>) -> bool {
        for it in self.planned.uses() {
            if let Use::Calls(id, ..) = *it
                && let Some(callee) = self.plan.closed().find(id)
            {
                for opaque in statements::opaque_types_under(self.plan.summaries(), callee) {
                    if opaque.id() == items.ty.id() {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub(super) fn make_outline(&mut self, items: &Items<'a>) -> Result<(), Unsupported> {
        let (x, mut parts, mut fields) = (self.exprs, Vec::new(), Vec::new());
        for Slot { name, sort, .. } in self.own_slots() {
            let (write, read) = match *sort {
                Sort::Lifetime | Sort::HiddenLifetime => ("lifetime_generic", "generic_lifetime"),
                Sort::Const => ("number_generic", "generic_number"),
                _ => {
                    return self.unsupported(
                        "an `async fn` that calls itself, and takes a type, a `dyn` or a function pointer; let it call a plain function that boxes the future as a `dyn`",
                    );
                }
            };
            let at = [x.the("name"), x.number(count(parts.len()))];
            fields.push((x.common(name), x.call(read, &at)));
            parts.push(x.call(write, &[x.field(x.the("generics"), name)]));
        }

        let written = x.call("generics_name", &[x.list(&parts)]);
        let generics = x.record(Braces::Value, &fields);
        let function = x.given("generics", generics, self.cite_carried("function"));
        let earns = self.earns(items.ty, "outline_earns", &[]);
        let body = self.hidden_record(items, written, x.library("not_yet_defined"), earns);
        self.polling.outline = Some(Outline {
            ty: self.import(&statements::hidden_record(items.ty), &[]),
            body,
            written,
            function: x.function(&["declarations", "name"], function),
        });
        Ok(())
    }

    fn cite_outline(&self) -> Option<Expr<'a>> {
        self.polling.outline?;
        let name = self.written_name("outline");
        Some(self.exprs.global(&self.modules.given, &name))
    }

    /// The instance that a definition's type or body gets. A subject has the whole record already.
    pub(crate) fn outline_for(&self, term: Expr<'a>) -> Option<Expr<'a>> {
        let outline = self.cite_outline()?;
        match self.exprs.node(term) {
            Node::LetInstance(it, _) if it == self.cite("hidden") => None,
            _ => Some(outline),
        }
    }

    /// It comes before the function's other definitions, as loop invariants may need it.
    pub(crate) fn outline_definition(&self) -> Result<Option<Definition>, Unsupported> {
        let Some(outline) = self.polling.outline else {
            return Ok(None);
        };
        Ok(Some(Definition {
            name: self.written_name("outline"),
            role: Role::Given,
            ty: self.export_as_is(outline.ty)?,
            body: self.export_as_is(outline.body)?,
        }))
    }

    /// The outline, with its definition.
    pub(super) fn completed_outline(&self, items: &Items<'a>) -> Option<Expr<'a>> {
        let (x, outline, cited) = (self.exprs, self.polling.outline?, self.cite_outline()?);
        let mut fields = Vec::new();
        for name in ["Value", "read", "arguments"] {
            fields.push((name, x.field(cited, name)));
        }
        fields.push((
            "definition",
            x.call("recursive_definition", &[outline.function]),
        ));
        fields.push(("Future", x.field(cited, "Future")));
        if items.drop.is_some() {
            fields.push(("Drop", x.field(cited, "Drop")));
        }
        let is_sent = x.constantly(x.constantly(x.refl()));
        fields.extend(self.earns(items.ty, "recursive_earns", &[outline.function, is_sent]));
        Some(x.value(&fields))
    }

    /// The field `generics` of its `AsyncFunction`.
    pub(super) fn future_naming(&self) -> Expr<'a> {
        match self.polling.outline {
            Some(outline) => self.exprs.call("named_by_generics", &[outline.written]),
            None => self.exprs.library("named_by_body"),
        }
    }

    /// The lemma that gives its `IsHidden`.
    pub(super) fn hiding_rule(&self) -> Expr<'a> {
        match self.polling.outline {
            Some(outline) => self.exprs.call("its_recursive_type", &[outline.function]),
            None => self.exprs.library("its_own_type"),
        }
    }
}
