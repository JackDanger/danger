// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds that a closure's parameters imply on the lifetimes that each call picks.

use super::{Form, Region, Shape, Value};
use types::{HeadRef, Reading};

/// What binds those lifetimes.
#[derive(Clone, Copy)]
pub(crate) enum Binder {
    /// A closure's own method.
    Method,
    /// A `for<'a>`.
    Bound,
}

impl Binder {
    fn index_of(self, region: Region) -> Option<u32> {
        match (self, region) {
            (Binder::Method, Region::OfCall(index)) => Some(index),
            (Binder::Bound, Region::Bound { depth: 0, index }) => Some(index),
            _ => None,
        }
    }

    fn region(self, index: u32) -> Region {
        match self {
            Binder::Method => Region::OfCall(index),
            Binder::Bound => Region::Bound { depth: 0, index },
        }
    }

    /// In each pair, the second outlives the first.
    pub(crate) fn related<'a>(
        self,
        tuple: &Value<'a>,
        output: &Value<'a>,
    ) -> Vec<(Region, Region)> {
        self.related_by(self.arguments(tuple), output)
    }

    fn related_by<'a>(
        self,
        parameters: Vec<&Value<'a>>,
        output: &Value<'a>,
    ) -> Vec<(Region, Region)> {
        let mut pairs = Vec::new();
        for it in types::related_by_call(&self, parameters, output) {
            if let Some(longer) = it.ty.regions().get(it.position) {
                pairs.push((self.region(it.picked), *longer));
            }
        }
        pairs
    }
}

impl<'a> Reading<'a> for Binder {
    type Type = Value<'a>;

    fn head(&self, ty: &Value<'a>) -> Option<HeadRef<'a>> {
        match (ty.form(), ty.shape()) {
            (Form::Other(head), _) => Some(*head),
            (_, Shape::Built(head)) => Some(HeadRef::Plain(head)),
            _ => None,
        }
    }

    fn arguments<'t>(&self, ty: &'t Value<'a>) -> Vec<&'t Value<'a>> {
        ty.children().as_slice().to_vec()
    }

    fn picked(&self, ty: &Value<'a>) -> Vec<Option<u32>> {
        let mut all = Vec::new();
        for region in ty.regions() {
            all.push(self.index_of(*region));
        }
        all
    }
}

/// Those of one of a `dyn`'s bounds.
pub fn related_in_dyn(bound: &Value<'_>) -> Vec<(Region, Region)> {
    if let (Some((of, _)), [tuple, fixed]) = (bound.as_bound(), bound.others())
        && of.is_for_calls()
        && let Form::Binding(_, output) = fixed.form()
    {
        return Binder::Bound.related(tuple, output);
    }
    Vec::new()
}

/// Those of a function pointer.
pub fn related_in_pointer(pointer: &Value<'_>) -> Vec<(Region, Region)> {
    match pointer.children().as_slice() {
        [output, parameters @ ..] => Binder::Bound.related_by(parameters.to_vec(), *output),
        [] => Vec::new(),
    }
}
