// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds that a closure's parameters imply on the lifetimes that each call picks.

use super::{Arguments, Node, Region, Value};
use base::checked;
use types::{HeadRef, Reading, TraitRef};

/// What binds those lifetimes.
#[derive(Clone, Copy)]
pub enum Picker {
    /// A closure's own method.
    Method,
    /// A header's `for<'a>`.
    Bound,
    /// A `dyn` that is nested this deeply.
    Code(u32),
}

impl Picker {
    fn index_of(self, region: &Region) -> Option<u32> {
        match (self, region) {
            (Picker::Method, Region::OfCall(index)) | (Picker::Bound, Region::OfBound(index)) => {
                Some(checked::to_u32(*index))
            }
            (Picker::Code(own), Region::OfCode(inner, index)) if own == *inner => Some(*index),
            _ => None,
        }
    }

    fn region(self, index: u32) -> Region {
        match self {
            Picker::Method => Region::OfCall(index as usize),
            Picker::Bound => Region::OfBound(index as usize),
            Picker::Code(inner) => Region::OfCode(inner, index),
        }
    }

    /// In each pair, the second outlives the first.
    pub fn related<'a>(self, tuple: &Value<'a>, output: &Value<'a>) -> Vec<(Region, Region)> {
        self.related_by(self.arguments(tuple), output)
    }

    fn related_by<'a>(
        self,
        parameters: Vec<&Value<'a>>,
        output: &Value<'a>,
    ) -> Vec<(Region, Region)> {
        let mut pairs = Vec::new();
        for it in types::related_by_call(&self, parameters, output) {
            if let Node::Built(_, arguments) = it.ty.as_added()
                && let Some(longer) = arguments.regions.get(it.position)
            {
                pairs.push((self.region(it.picked), longer.clone()));
            }
        }
        pairs
    }
}

impl<'a> Reading<'a> for Picker {
    type Type = Value<'a>;

    fn head(&self, ty: &Value<'a>) -> Option<HeadRef<'a>> {
        match ty.as_added() {
            Node::Built(head, _) => Some(*head),
            _ => None,
        }
    }

    fn arguments<'t>(&self, ty: &'t Value<'a>) -> Vec<&'t Value<'a>> {
        let mut all = Vec::new();
        if let Node::Built(_, arguments) = ty.as_added() {
            for value in &arguments.values {
                all.push(value);
            }
        }
        all
    }

    fn picked(&self, ty: &Value<'a>) -> Vec<Option<u32>> {
        let mut all = Vec::new();
        if let Node::Built(_, arguments) = ty.as_added() {
            for region in &arguments.regions {
                all.push(self.index_of(region));
            }
        }
        all
    }
}

/// Those of a function pointer, whose first argument is its result.
pub fn related_in_pointer<'a>(
    pointer: &Arguments<'a>,
    output: &Value<'a>,
) -> Vec<(Region, Region)> {
    let mut parameters = Vec::new();
    for parameter in pointer.values.iter().skip(1) {
        parameters.push(parameter);
    }
    Picker::Code(pointer.inner).related_by(parameters, output)
}

/// Those of one of a `dyn`'s bounds, which has these arguments.
pub fn related_in_dyn(of: TraitRef<'_>, bound: &Arguments<'_>) -> Vec<(Region, Region)> {
    match bound.values.as_slice() {
        [tuple, output] if of.is_for_calls() => Picker::Code(bound.inner).related(tuple, output),
        _ => Vec::new(),
    }
}
