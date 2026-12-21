// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Empty buffers, so that laying out a type seldom allocates.

use crate::environment::Environment;
use crate::memo::Contents;
use crate::shape::{Parts, Shape};
use crate::variant::{Field, Variant};
use base::{Id, IdVec};
use std::mem;

#[derive(Drop)]
pub(crate) struct Spares {
    environments: Vec<Environment>,
    variants: Vec<IdVec<Variant, Variant>>,
    fields: Vec<IdVec<Field, Field>>,
    pub(crate) tags: Vec<u64>,
}

impl Spares {
    pub(crate) fn new() -> Self {
        Spares {
            environments: Vec::new(),
            variants: Vec::new(),
            fields: Vec::new(),
            tags: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn take_environment(&mut self) -> Environment {
        self.environments.pop().unwrap_or(Environment::new())
    }

    #[inline]
    pub(crate) fn take_variants(&mut self, count: usize) -> IdVec<Variant, Variant>
        ensures { result ≡ [] }
    {
        let Some(mut variants) = self.variants.pop() else {
            return IdVec::with_capacity(count);
        };
        variants.clear();
        variants
    }

    #[inline]
    pub(crate) fn take_fields(&mut self, count: usize) -> IdVec<Field, Field>
        ensures { result ≡ [] }
    {
        let Some(mut fields) = self.fields.pop() else {
            return IdVec::with_capacity(count);
        };
        fields.clear();
        fields
    }

    #[inline]
    pub(crate) fn keep_environment(&mut self, environment: Environment) {
        self.environments.push(environment);
    }

    #[inline]
    pub(crate) fn keep_fields(&mut self, fields: IdVec<Field, Field>) {
        self.fields.push(fields);
    }

    pub(crate) fn keep_variants(&mut self, used: IdVec<Variant, Variant>) {
        let mut variants = used;
        for index in 0..variants.len() {
            let variant = variants.at_mut(Id::new(index));
            let fields = mem::replace(&mut variant.fields, IdVec::new());
            self.keep_fields(fields);
        }
        self.variants.push(variants);
    }

    pub(crate) fn keep_contents(&mut self, contents: Contents) {
        let Contents::Instance(shape) = contents else {
            return;
        };
        let Shape {
            tag: _,
            untagged: _,
            parts,
        } = shape;
        if let Parts::Variants(variants) = parts {
            self.keep_variants(variants);
        }
    }
}
