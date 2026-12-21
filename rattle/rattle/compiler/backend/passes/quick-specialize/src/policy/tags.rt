// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Enums with many written discriminants. Code that has been specialized finds their variants by a
//! test for each, at every read, where a function as it was written tests only the tags that it names.

use crate::lender::Lender;
use crate::library::Defined;
use limits::{FEWEST_BYTES_WITH_MANY_TAGS, MAX_TAG_TESTS};
use mir::{AllStatements, Body, Declaration, List, Rvalue, Statement, Term};

/// Whether a function is better compiled as it was written.
#[never_panics]
pub(crate) fn stays_as_written(lender: &Lender<'_, '_, '_>, function: Defined<'_>) -> bool {
    let Some(packed) = function.body else {
        return false;
    };
    let function = packed.get();
    let bytes = function.body.byte_len();
    if bytes < FEWEST_BYTES_WITH_MANY_TAGS {
        return false;
    }
    let mut most = 0;
    for term in function.generics.terms {
        most = most.max(tags_with_gaps(lender, term));
    }
    most.saturating_mul(bytes) > MAX_TAG_TESTS
        && most.saturating_mul(reads(function.body)) > MAX_TAG_TESTS
}

#[never_panics]
fn tags_with_gaps(lender: &Lender<'_, '_, '_>, term: Term<'_>) -> usize {
    if let Term::Named(id, _) = term
        && let Some(declared) = lender.declaration(id)
        && let Declaration::Type(it) = declared.declaration.get()
    {
        let count = it.repr.discriminants.len();
        if has_gaps(it.repr.discriminants) {
            return count;
        }
    }
    0
}

#[never_panics]
fn has_gaps(discriminants: List<'_, i64>) -> bool {
    let mut next = None;
    for number in discriminants {
        if next.is_some() && next != Some(number) {
            return true;
        }
        next = Some(number.wrapping_add(1));
    }
    false
}

/// Of any enum's variant.
#[never_panics]
fn reads(body: Body<'_>) -> usize {
    let mut count = 0usize;
    for statement in AllStatements::new(body) {
        if let Statement::Assign(_, Rvalue::VariantOf(_) | Rvalue::VariantAt(_)) = statement {
            count = count.saturating_add(1);
        }
    }
    count
}
