// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts of a type that have been evaluated, since a witness repeats its inner ones.

use crate::terms::digests::are_equal;
use crate::terms::instances::Type;
use crate::terms::rows::{Key, Rows, mix};
use statements::Value;
use std::slice::from_ref;

#[derive(Drop)]
pub(super) struct Evaluated<'a>(Rows<(Type<'a>, Value<'a>)>);

impl<'a> Key<(Type<'a>, Value<'a>)> for Type<'a> {
    fn hash(&self) -> u64 {
        mix(self.digest.hash, 1)
    }

    fn is_of(&self, row: &(Type<'a>, Value<'a>)) -> bool {
        are_equal(from_ref(self), from_ref(&row.0))
    }
}

impl<'a> Evaluated<'a> {
    pub(super) fn new() -> Self {
        Evaluated(Rows::new())
    }

    pub(super) fn find(&self, ty: &Type<'a>) -> Option<Value<'a>> {
        if ty.parts.is_empty() {
            return None;
        }
        Some(self.0.find(ty)?.1.clone())
    }

    pub(super) fn add(&self, ty: &Type<'a>, value: &Value<'a>) {
        if !ty.parts.is_empty() {
            self.0.add(ty, (ty.clone(), value.clone()));
        }
    }
}

/// One of each type, so that comparing two seldom needs a walk.
#[derive(Drop)]
pub(super) struct Made<'a>(Rows<Type<'a>>);

impl<'a> Key<Type<'a>> for Type<'a> {
    fn hash(&self) -> u64 {
        mix(self.digest.hash, 1)
    }

    fn is_of(&self, row: &Type<'a>) -> bool {
        are_equal(from_ref(self), from_ref(row))
    }
}

impl<'a> Made<'a> {
    pub(super) fn new() -> Self {
        Made(Rows::new())
    }

    pub(super) fn only(&self, ty: Type<'a>) -> Type<'a> {
        self.0.add(&ty, ty.clone()).clone()
    }
}
