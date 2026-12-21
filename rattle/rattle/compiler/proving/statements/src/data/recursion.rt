// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a recursive type's values are read.
//!
//! A ring's are data types (`rings.rt`), and an `impl Model` gives its own. Any other's are the logic's `Unseen`:
//! each is its whole model, so a clause can compare two, but can't see their fields.

use crate::Summaries;
use crate::data::reading::note_carriers;
use crate::data::rings::is_cut_by_models;
use crate::data::values::{is_mutually_recursive, own_types_reached};
use crate::data::{Ring, is_recursive};
use types::{DataRef, ProofView};

/// Only a type's own crate sees all the fields that decide this.
pub(crate) fn note_recursion(summaries: &mut Summaries, ty: DataRef<'_>) {
    let recurs = is_recursive(ty) || is_mutually_recursive(ty, &own_types_reached(ty));
    if !recurs || summaries.is_in_a_ring(ty.id()) {
        return;
    }

    let is_plain = ty.get().proof_view() == ProofView::Plain;
    if let Some(ring) = &Ring::of(ty) {
        summaries.insert_in_rings(&ring.ids());
    } else if is_plain && !is_cut_by_models(ty) {
        summaries.insert_unseen(&[ty.id()]);
    } else {
        if !is_plain && is_cut_by_models(ty) {
            summaries.insert_in_rings(&[ty.id()]);
        }
        if ty.get().proof_view() != ProofView::Custom {
            note_carriers(summaries, ty);
        }
    }
}

/// Whether a type's reader doesn't compute, so that it has the equation `X-unfolds`.
pub fn has_recursive_reader(summaries: &Summaries, ty: DataRef<'_>) -> bool {
    summaries.is_in_a_ring(ty.id()) || ty.get().proof_view() != ProofView::Plain && is_recursive(ty)
}
