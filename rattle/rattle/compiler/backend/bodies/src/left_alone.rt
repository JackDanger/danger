// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why the optimizer leaves a function alone.

use crate::summary::optimized_size;
use mir::Function;

#[derive(Clone, Copy)]
pub enum LeftAlone {
    TooLarge,
    ReadConstant,
    WithWitness,
}

impl LeftAlone {
    pub fn of(function: &Function<'_>) -> Option<LeftAlone> {
        optimized_size(function).err()
    }
}
