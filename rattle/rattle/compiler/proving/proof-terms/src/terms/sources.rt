// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that have been stated in the function's scope, so that each is stated once.

use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use crate::terms::rows::{Key, Rows, mix};
use std::sync::Arc;
use types::{Head, HeadRef, LangItem, Scalar};

#[derive(Clone, Drop)]
struct Source<'a> {
    ty: Type<'a>,
    term: Expr<'a>,
}

/// A body has the library's impl for a header's built-in `Drop`. A name that keeps invariants spells those
/// two differently, though they compute to the same.
fn is_same_drop(built_in: &Type<'_>, other: &Type<'_>) -> bool {
    matches!(other.head, Head::Impl(_))
        && matches!(built_in.named, HeadRef::BuiltIn(of) if of.item().lang() == Some(LangItem::Drop))
}

fn mix_level(hash: u64, ty: &Type<'_>) -> u64 {
    if matches!(ty.head, Head::Impl(_) | Head::BuiltIn(_)) {
        return hash;
    }

    let mut hash = mix(
        hash,
        match ty.head {
            Head::Named(id) => id.to_bits(),
            Head::Scalar(Scalar::Int(int)) => int as u64,
            Head::Parameter(index) => 16 + index as u64,
            Head::Number(value) => value,
            _ => ty.parts.len() as u64,
        },
    );
    for lifetime in &ty.lifetimes {
        hash = mix(hash, lifetime.number as u64);
    }
    hash
}

impl<'a> Key<Source<'a>> for Type<'a> {
    /// Of two levels.
    fn hash(&self) -> u64 {
        let mut hash = mix_level(1, self);
        for part in &self.parts {
            hash = mix_level(hash, part);
        }
        hash
    }

    fn is_of(&self, row: &Source<'a>) -> bool {
        share_a_source(self, &row.ty)
    }
}

pub(super) fn share_a_source<'a>(one: &Type<'a>, other: &Type<'a>) -> bool {
    let (mut pending, mut next) = (Vec::new(), Some((one, other)));
    while let Some((left, right)) = next {
        if !Arc::ptr_eq(left, right) && !is_same_drop(left, right) && !is_same_drop(right, left) {
            if left.head != right.head
                || left.lifetimes != right.lifetimes
                || left.fixed != right.fixed
                || left.levels != right.levels
                || left.parts.len() != right.parts.len()
            {
                return false;
            }
            for pair in left.parts.iter().zip(right.parts.iter()) {
                pending.push(pair);
            }
        }
        next = pending.pop();
    }
    true
}

#[derive(Drop)]
pub(crate) struct Sources<'a>(Rows<Source<'a>>);

impl<'a> Sources<'a> {
    pub(crate) fn new() -> Self {
        Sources(Rows::new())
    }

    pub(crate) fn find(&self, ty: &Type<'a>) -> Option<Expr<'a>> {
        Some(self.0.find(ty)?.term)
    }

    pub(crate) fn add(&self, ty: &Type<'a>, term: Expr<'a>) {
        let row = Source {
            ty: ty.clone(),
            term,
        };
        self.0.add(ty, row);
    }
}
