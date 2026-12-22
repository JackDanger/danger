// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `mem::discriminant`, which is the one function that `IsEnum` bounds.

use base::ItemId;
use types::{Head, Item, Parameter};

/// MIR can't read the variant of a type parameter, so each use of this function becomes a call, and
/// each call is expanded.
pub fn reads_variant(function: &Item, is_enum: Option<ItemId>) -> bool {
    let (table, parameters) = (function.table(), function.generics().parameters());
    let Some(&Parameter::Witness(bound)) = parameters.get(1) else {
        return false;
    };
    table.has(bound)
        && matches!(table.head_at(bound), Head::Bound { trait_id, .. } if Some(trait_id) == is_enum)
}
