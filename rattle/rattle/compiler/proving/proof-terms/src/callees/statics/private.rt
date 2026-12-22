// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading the private fields of another crate's struct.
//!
//! We don't know their types, so a reader follows the value's MIR, and the logic works out each type's name.

use super::scalars::{are_scalars, has_wide_positive};
use super::{Known, Next, Reader, Readers, Reading, Values};
use crate::Unsupported;
use crate::builder::Builder;
use crate::terms::expr::{Expr, count};
use crate::terms::forms::Outline;
use crate::walks::Visit;
use goals::{Layout, Use};
use mir::Constant;
use types::{DataRef, Head, HeadRef, KindRef, ProofView};

const NOT_READABLE: &str =
    "a constant or a static with another crate's private field that holds a pointer, a cell, or a private or generic type with an invariant";

impl<'a> Builder<'a> {
    /// One reader for all of these values of the type with this name.
    pub(super) fn read_by_name(
        &mut self,
        walk: &mut Readers<'a>,
        name: Expr<'a>,
        constants: Vec<Constant<'a>>,
    ) -> Result<Next<'a>, Unsupported> {
        let x = self.exprs;
        let (ty, length) = match constants.first() {
            Some(Constant::Aggregate(ty, _, parts)) => (*ty, parts.len()),
            Some(Constant::Repeat(ty, times, _)) => (*ty, *times as usize),
            None => {
                return Ok(
                    walk.fold.value(Reading {
                        reader: x.library("no_reader"),
                        law: x.call("reads_nothing", &[name]),
                    }),
                );
            }
            _ if are_scalars(&constants) && !has_wide_positive(&constants) => {
                return Ok(
                    walk.fold.value(Reading {
                        reader: x.call("any_scalar_reader", &[name]),
                        law: x.call("reads_any_scalar", &[name, x.refl()]),
                    }),
                );
            }
            _ => return self.unsupported(NOT_READABLE),
        };

        match walk
            .above
            .last()
            .and_then(|within| self.plan.values().layout(*within, ty))
        {
            Some(Layout::Array) => {
                let element = Known::Name(x.call("type_of_element", &[name]));
                self.read_arrays(walk, element, length as u64, constants)
            }
            Some(Layout::Fields(id)) => match self.plan.closed().find(id).map(|it| it.kind()) {
                Some(KindRef::Type(data)) => self.read_named(walk, data, name, constants),
                None if id == statements::tuple_id(length) => {
                    let description = self.description_of(HeadRef::Plain(Head::Tuple), &[], length);
                    self.read_described(walk, (description, name), &[length], constants)
                }
                None
                    if !self.has_invariant(Head::Named(id))
                        && let Some(description) = self.plan.private_type(id) => {
                    // Nothing here says whether it has an `impl Owns`.
                    self.doubt = self.doubt.or(Some(NOT_READABLE));
                    self.read_described(
                        walk,
                        (self.import(&description, &[]), name),
                        self.plan.field_counts(id),
                        constants,
                    )
                }
                _ => self.unsupported(NOT_READABLE),
            },
            _ => self.unsupported(NOT_READABLE),
        }
    }

    /// MIR says all of a type that takes no parameter.
    fn read_named(
        &self,
        walk: &mut Readers<'a>,
        data: DataRef<'a>,
        name: Expr<'a>,
        constants: Vec<Constant<'a>>,
    ) -> Result<Next<'a>, Unsupported> {
        let (head, generics) = (HeadRef::Named(data), data.item().generics());
        if generics.parameters().is_empty() {
            let lifetimes = vec![self.exprs.list(&[]); generics.lifetimes().len()];
            let outline = Outline {
                head,
                lifetimes,
                levels: Vec::new(),
            };
            let ty = self.formed(outline, Vec::new());
            return Ok(Visit::Enter(Values::Of(Known::Type(ty), constants)));
        }

        let (id, uses) = (data.id(), self.planned.uses());
        if data.get().proof_view() == ProofView::Custom
            || self.has_invariant(Head::Named(id))
            || !uses.contains(&Use::Layout(id))
            || !uses.contains(&Use::Ownership(id))
        {
            return self.unsupported(NOT_READABLE);
        }

        let mut counts = Vec::new();
        for variant in data.get().variants() {
            counts.push(if variant.has_hidden_fields() {
                field_count(&constants)
            } else {
                variant.fields().len()
            });
        }
        self.read_described(
            walk,
            (self.description_of(head, &[], 0), name),
            &counts,
            constants,
        )
    }

    /// `counts` has how many fields each variant has.
    fn read_described(
        &self,
        walk: &mut Readers<'a>,
        (description, name): (Expr<'a>, Expr<'a>),
        counts: &[usize],
        constants: Vec<Constant<'a>>,
    ) -> Result<Next<'a>, Unsupported> {
        let mut variants = Vec::new();
        for total in counts {
            let mut fields = Vec::new();
            self.add_by_name(
                &mut fields,
                (description, name),
                count(variants.len()),
                *total,
            );
            variants.push(fields);
        }
        self.read_fields(
            walk,
            &variants,
            constants,
            Reader::Data(
                self.declared_as(self.own_givens(), description, name, self.exprs.refl()),
                None,
            ),
        )
    }

    /// Adds a variant's remaining fields, until there are `total`. Private ones follow the public ones.
    pub(super) fn add_by_name(
        &self,
        fields: &mut Vec<Known<'a>>,
        (description, name): (Expr<'a>, Expr<'a>),
        variant: u32,
        total: usize,
    ) {
        let x = self.exprs;
        for index in fields.len()..total {
            let field = [description, name, x.number(variant), x.number(count(index))];
            fields.push(Known::Name(x.call("type_of_payload", &field)));
        }
    }
}

/// Of a struct that has these values.
pub(super) fn field_count(constants: &[Constant<'_>]) -> usize {
    match constants.first() {
        Some(Constant::Aggregate(_, _, fields)) => fields.len(),
        _ => 0,
    }
}
