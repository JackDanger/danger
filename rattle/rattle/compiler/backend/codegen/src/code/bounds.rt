// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The limit at which the tables give up.

use limits::MAX_TERMS;
use mir::Function;

/// What any backend's code has to keep to, since it gets a recipe.
#[never_panics]
pub fn has_few_terms(function: &Function<'_>) -> bool {
    let generics = &function.generics;
    generics.parameter_count <= MAX_TERMS
        && generics.terms.len() <= (MAX_TERMS - generics.parameter_count) as usize
}
