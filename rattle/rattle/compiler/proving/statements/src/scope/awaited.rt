// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The future that a `dyn`'s method returns.

use super::by_lifetimes::{arguments, then};
use super::{Arguments, Form, Region, Scope, Sort, Value};
use crate::Error;
use crate::callable::Constraint;
use crate::names::logic;
use antt::Term;
use types::{Awaited, ContentRef, FAMILY_TYPE, Head, HeadRef, HiddenFuture, PartRef};

/// `Future`'s part after `Self`.
const OUTPUT: u32 = 1;

/// In a body that opens the `dyn`.
#[derive(Clone, Drop)]
pub(super) struct OpenedFuture<'a> {
    pub(super) hidden: HiddenFuture<'a>,
    /// That of its type. Those of the two families follow.
    first_slot: usize,
    pub(super) family: Value<'a>,
    pub(super) bounds: Value<'a>,
    /// The slot of its `Drop` and of its `Future`, each with its witness's number.
    others: Vec<(usize, usize)>,
}

impl<'a> OpenedFuture<'a> {
    /// What stands for a slot, if it is one of this future's. `opened` is the logic's `OpenedType`.
    pub(super) fn slot(&self, index: usize, opened: Term) -> Option<Term> {
        let (hidden, family) = (self.hidden, self.hidden.it.family);
        let number = match index.checked_sub(self.first_slot)? {
            0 => {
                let name = logic("open_type")
                    .apply(Term::project(opened, "open_types"))
                    .apply(Term::Number(hidden.witness as u64))
                    .apply(Term::Number(family.index() as u64));
                return Some(match family.lifetime_count() {
                    0 => logic("plain_future").apply(name),
                    count => logic("opened_future")
                        .apply(name)
                        .apply(Term::Number(count as u64)),
                });
            }
            1 => hidden.first,
            2 => hidden.first.saturating_add(1),
            _ => self.others.iter().find(|it| it.0 == index)?.1,
        };
        Some(Term::project(opened, "witnesses").apply(Term::Number(number as u64)))
    }
}

impl<'a> Scope<'a> {
    /// `dyn Future<Output = ..> + Drop`, from the witness of the future's bounds.
    pub(crate) fn object_for(
        &mut self,
        bounds: &Value<'a>,
        it: Awaited<'a>,
    ) -> Result<Value<'a>, Error> {
        let (future, drop) = (
            self.part(bounds, it.future.0)?,
            self.part(bounds, it.drop.0)?,
        );
        let output = self.part(&future, OUTPUT)?;
        let binding = self.add_node(Form::Binding(OUTPUT, output), Arguments::none(), &[]);

        let of_future = Arguments {
            values: vec![binding],
            regions: Vec::new(),
            levels: future.levels().to_vec(),
        };
        let of_drop = Arguments {
            levels: drop.levels().to_vec(),
            ..Arguments::none()
        };
        let values = vec![
            self.add_node(
                Form::Other(HeadRef::Bound {
                    of: it.future.1.of,
                    binds: 0,
                    has_self: false
                }),
                of_future,
                &[]
            ),
            self.add_node(
                Form::Other(HeadRef::Bound {
                    of: it.drop.1.of,
                    binds: 0,
                    has_self: false
                }),
                of_drop,
                &[]
            ),
        ];
        let listed = Arguments {
            values,
            regions: vec![Region::Static],
            levels: Vec::new(),
        };
        Ok(self.add_node(Form::Other(HeadRef::Plain(Head::Dyn)), listed, &[]))
    }

    /// `outer` is the opened witness that has it, and `path` leads to that.
    pub(super) fn open_future(
        &mut self,
        hidden: HiddenFuture<'a>,
        ty: &Value<'a>,
        outer: &Value<'a>,
        path: &[u32],
    ) -> Result<OpenedFuture<'a>, Error> {
        let (it, first_slot, mut inside) = (hidden.it, self.slots().len(), outer.arguments());
        inside.values.push(outer.clone());
        Ok(OpenedFuture {
            hidden,
            first_slot,
            family: self.assume_family(
                it.family,
                ty,
                &inside,
                None,
                &then(path, it.family.index()),
            )?,
            bounds: self.assume_family(
                it.bounds,
                ty,
                &inside,
                None,
                &then(path, it.bounds.index()),
            )?,
            others: Vec::new(),
        })
    }

    /// These may mention any of the outer witness's parts, so those come first.
    pub(super) fn add_future_bounds(
        &mut self,
        future: &mut OpenedFuture<'a>,
        path: &[u32],
    ) -> Result<(), Error> {
        let (it, inside) = (future.hidden.it, self.bound_of(&future.bounds)?.1);
        let (given, parts) = (
            arguments(it.family.lifetime_count()),
            it.bounds.as_trait().parts(),
        );
        for (position, part) in parts.iter().enumerate() {
            let PartRef::Witness(bound) = part else {
                continue;
            };
            let at = self.evaluate_bound(*bound, &inside)?;
            let witness = self.add_node(Form::Assumed(bound.of), at, &given);
            for child in bound.ty.children() {
                let written = match child.content() {
                    Some(ContentRef::Binding(_, given)) => given,
                    _ => child,
                };
                let value = self.evaluate(written, &inside)?;
                self.add_part(&witness, value);
            }
            self.add_part(&future.bounds, witness);

            if !bound.of.get().is_marker() {
                let index = base::checked::to_u32(position);
                let name = self.unused_name(String::from("this-future"));
                let slot = self.add_slot(
                    &name,
                    Sort::Witness,
                    &then(&then(path, it.bounds.index()), index),
                )?;
                let offset = if index == it.drop.0 { 2 } else { 3 };
                future
                    .others
                    .push((slot.index, future.hidden.first.saturating_add(offset)));
            }
        }
        Ok(())
    }

    /// Those that the logic's `as_awaited` puts after the method's.
    pub(super) fn future_constraints(
        &mut self,
        future: &OpenedFuture<'a>,
    ) -> Result<Vec<Constraint<'a>>, Error> {
        let it = future.hidden.it;
        let mut all = vec![
            Constraint::Part(future.family.clone(), FAMILY_TYPE),
            Constraint::Part(future.bounds.clone(), it.drop.0),
            Constraint::Part(future.bounds.clone(), it.future.0),
        ];
        for (index, bound) in [it.drop, it.future] {
            let method = bound
                .of
                .methods()
                .first()
                .copied()
                .ok_or(Error::IncompleteCore)?;
            let witness = self.part(&future.bounds, index)?;
            all.push(Constraint::Part(witness.clone(), 0));
            all.push(Constraint::Method(witness, 0, method));
        }
        Ok(all)
    }
}
