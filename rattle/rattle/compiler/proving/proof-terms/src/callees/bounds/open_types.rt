// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `for<'a>` bound that leaves an associated type open is met at each `'a` in turn.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use types::{ItemRef, ParameterRef};

/// The positions of such bounds among an item's parameters.
fn open_bounds(item: ItemRef<'_>) -> Vec<usize> {
    let mut positions = Vec::new();
    for (position, parameter) in item.parameters().iter().enumerate() {
        if matches!(parameter, ParameterRef::Witness(bound) if bound.has_types_by_lifetimes()) {
            positions.push(position);
        }
    }
    positions
}

impl<'a> Builder<'a> {
    /// The same call, with each such witness at the lifetimes that are taken next.
    pub(crate) fn at_next_lifetimes(
        &mut self,
        called: &Called<'a>,
    ) -> Result<Called<'a>, Unsupported> {
        let (item, mut opened) = (called.function.item(), called.clone());
        let positions = open_bounds(item);
        if positions.is_empty() {
            return Ok(opened);
        }

        let (mut terms, mut variables, own) = (self.terms(), self.first_variables(), self.itself());
        let mut at = self.evaluate_all(
            &mut terms,
            &called.lifetimes,
            called.function.levels,
            &called.arguments,
            &mut variables,
        )?;
        self.stated(terms.scope.open_witnesses(item, &mut at))?;
        for position in positions {
            if let Some(value) = at.values.get(position)
                && let Some(argument) = opened.arguments.get_mut(position)
            {
                *argument = self.translate(&mut terms, value, &own, &variables);
            }
        }
        Ok(opened)
    }
}
