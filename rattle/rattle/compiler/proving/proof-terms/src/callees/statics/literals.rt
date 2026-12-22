// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Goals see a promoted value, like `&[1, 2]`, as they would if the function built it.

use super::parts_of;
use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Node};
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::walks::{Fold, Visit};
use base::ItemId;
use mir::Constant;
use types::{Head, IntTy, Scalar, WideBits};

/// What waits for the terms of its parts.
#[derive(Drop)]
enum Whole<'a> {
    Reference,
    Array,
    Slice,
    Variant(Type<'a>, u32),
}

type Part<'a> = (Type<'a>, Constant<'a>);

impl<'a> Builder<'a> {
    /// There is none unless the static is a promoted one, and its value is plain and has no private field.
    pub(super) fn promoted_value(&mut self, id: ItemId, ty: &Type<'a>) -> Option<Expr<'a>> {
        self.source.closures().iter().find(|it| it.id() == id)?;
        self.plain_value(id, ty)
    }

    /// The same for any read-only static, such as a string's.
    pub(super) fn plain_value(&mut self, id: ItemId, ty: &Type<'a>) -> Option<Expr<'a>> {
        let (values, (mut terms, stated, _)) = (self.plan.values(), self.in_own_scope(ty).ok()?);
        let whole = values.value_in(id)?;
        values.model_as(&mut terms.scope, stated, id, &whole)?;

        let (mut fold, mut visit) = (Fold::new(), Visit::Enter((ty.clone(), whole)));
        loop {
            visit = match visit {
                Visit::Enter((ty, Constant::Scalar(_, bits))) => fold.value(self.term_of_bits(
                    ty.head, bits,
                )?),
                Visit::Enter((ty, constant)) => {
                    let (parts, whole) = self.split_value(ty, constant)?;
                    fold.after(parts, whole)
                }
                Visit::Leave(whole, parts) => fold.value(self.join_terms(&whole, &parts)?),
                Visit::Done(term) => return Some(term),
            };
        }
    }

    fn split_value(
        &mut self,
        ty: Type<'a>,
        constant: Constant<'a>,
    ) -> Option<(Vec<Part<'a>>, Whole<'a>)> {
        if let Form::Reference(_, it) = ty.form() {
            return Some((
                vec![(it.target.clone(), self.value_behind(constant)?)],
                Whole::Reference,
            ));
        }

        let (variant, parts) = all_parts(constant)?;
        match ty.form() {
            Form::Array { element, .. } => Some((each_as(element, parts), Whole::Array)),
            Form::Slice { elements, .. } => {
                let (_, all) = all_parts(self.value_behind(parts.into_iter().next()?)?)?;
                Some((each_as(&elements.target, all), Whole::Slice))
            }
            _ if self.has_hidden_fields(ty.named) || self.is_unseen(ty.named) => None,
            _ => {
                let types = self.field_types(&ty).into_iter().nth(variant as usize)?;
                Some((
                    types.into_iter().zip(parts).collect(),
                    Whole::Variant(ty.clone(), variant),
                ))
            }
        }
    }

    fn value_behind(&self, pointer: Constant<'a>) -> Option<Constant<'a>> {
        match pointer {
            Constant::Static(id, _) => self.plan.values().value_in(id),
            _ => None,
        }
    }

    fn join_terms(&self, whole: &Whole<'a>, parts: &[Expr<'a>]) -> Option<Expr<'a>> {
        let x = self.exprs;
        let (ty, variant) = match whole {
            Whole::Reference => return Some(x.value(&[("now", *parts.first()?)])),
            Whole::Array => return Some(x.list(parts)),
            Whole::Slice => return Some(x.value(&[("now", x.list(parts))])),
            Whole::Variant(ty, variant) => (ty, *variant),
        };
        if self.has_constructors(ty.named) {
            return Some(x.apply(self.constructor(ty, variant), parts));
        }

        let fields: Vec<Typed<'a>> = parts.iter().map(|it| Typed::fixed(*it)).collect();
        if ty.head == Head::Tuple {
            return Some(Typed::tuple(x, &fields).term);
        }
        let (definition, mut named) = (self.definition(ty.named)?, Vec::new());
        for field in fields {
            named.push((self.own_field_name(definition, named.len()), field));
        }
        Some(Typed::record(x, &named).term)
    }

    fn term_of_bits(&self, head: Head, bits: u128) -> Option<Expr<'a>> {
        let (x, Head::Scalar(scalar)) = (self.exprs, head) else {
            return None;
        };
        let wide = |number: u128| x.add(Node::WideNumber(WideBits::new(number)));
        let integer = |number: u128| x.call("integer_of_natural", &[wide(number)]);
        Some(match scalar {
            Scalar::Int(IntTy::U128) => wide(bits),
            Scalar::Int(IntTy::I128) if bits <= u128::MAX / 2 => integer(bits),
            Scalar::Int(IntTy::I128) => x.call("integer_neg", &[integer(0u128.wrapping_sub(bits))]),
            Scalar::Int(IntTy::Isize) => self.signed_term(IntTy::I64, u64::try_from(bits).ok()?),
            _ => self.literal_term(scalar, u64::try_from(bits).ok()?).term,
        })
    }
}

/// A plain value has no long repeat.
fn all_parts<'a>(constant: Constant<'a>) -> Option<(u32, Vec<Constant<'a>>)> {
    let Constant::Repeat(_, times, element) = &constant else {
        return parts_of(constant);
    };
    let mut all = Vec::new();
    for _ in 0..*times {
        all.push(element.get());
    }
    Some((0, all))
}

fn each_as<'a>(ty: &Type<'a>, values: Vec<Constant<'a>>) -> Vec<Part<'a>> {
    let mut parts = Vec::new();
    for value in values {
        parts.push((ty.clone(), value));
    }
    parts
}
