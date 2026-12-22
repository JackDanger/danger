// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is known of a type from its parts, so that looking it up needs no walk.

use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use crate::terms::rows::mix;
use std::sync::Arc;
use types::{Head, Scalar};

#[derive(Clone, Copy)]
pub(crate) struct Digest {
    pub(super) hash: u64,
    /// Each parameter in it has a lower index.
    pub(super) parameter_limit: u32,
}

impl Digest {
    pub(super) fn of<'a>(head: Head, lifetimes: &[Expr<'a>], parts: &[Type<'a>]) -> Self {
        let mut hash = mix(1, number_for(head));
        for lifetime in lifetimes {
            hash = mix(hash, lifetime.number as u64);
        }

        let mut parameter_limit = match head {
            Head::Parameter(index) => index.saturating_add(1),
            _ => 0,
        };
        for part in parts {
            hash = mix(hash.rotate_left(5), part.digest.hash);
            parameter_limit = parameter_limit.max(part.digest.parameter_limit);
        }
        Digest {
            hash,
            parameter_limit,
        }
    }
}

fn number_for(head: Head) -> u64 {
    match head {
        Head::Named(id) | Head::Impl(id) | Head::BuiltIn(id) => id.to_bits(),
        Head::Scalar(Scalar::Int(int)) => int as u64,
        Head::Parameter(index) | Head::Part(index) => index as u64,
        Head::Number(value) => value,
        _ => 0,
    }
}

pub(crate) fn has_parameters(ty: &Type<'_>) -> bool {
    ty.digest.parameter_limit > 0
}

/// With the same lifetimes and levels.
pub(crate) fn are_equal<'a>(ones: &[Type<'a>], others: &[Type<'a>]) -> bool {
    let mut pending = vec![(ones, others)];
    while let Some((these, those)) = pending.pop() {
        if these.len() != those.len() {
            return false;
        }
        for (one, other) in these.iter().zip(those.iter()) {
            if Arc::ptr_eq(one, other) {
                continue;
            }
            if !begin_alike(one, other) {
                return false;
            }
            pending.push((one.parts.as_slice(), other.parts.as_slice()));
        }
    }
    true
}

fn begin_alike<'a>(one: &Type<'a>, other: &Type<'a>) -> bool {
    one.digest.hash == other.digest.hash
        && one.head == other.head
        && one.lifetimes == other.lifetimes
        && one.fixed == other.fixed
        && one.levels == other.levels
}
