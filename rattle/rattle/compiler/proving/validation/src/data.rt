// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Structs and enums.

use crate::ignoring;
use antt::Term;
use base::ItemId;
use descriptions::InRing;
use statements::{Library, Named, Summaries, has_recursive_reader, logic, type_parameters};
use types::{DataRef, ProofView};

pub fn is_as_declared(ty: DataRef<'_>, summaries: &Summaries) -> Term {
    let item = ty.item().get();
    let same = |count: usize| ignoring(count, logic("refl"));
    let is_named = Named::new()
        .with("has_id", same(0))
        .with("has_values", same(1))
        .with("has_name", same(2));
    let proof = Named::new()
        .with("is_named", is_named.into_record())
        .with("is_its_use", same(0));

    if ty.get().proof_view() == ProofView::Custom {
        return proof.with("decodes", same(3)).into_record();
    }

    let proof = proof
        .with(
            "data_type",
            Library::Contracts
                .cite(item, "type")
                .apply(logic("no_layout")),
        )
        .with("has_head", same(0));
    if ty.get().is_enum() && ty.get().variants().is_empty() {
        return proof.with("owns_nothing", same(3)).into_record();
    }

    proof
        .with(
            "reads_them",
            if has_recursive_reader(summaries, ty) {
                reads_recursively(ty)
            } else {
                same(5)
            },
        )
        .with("owns_them", same(3))
        .with("has_pins", same(1))
        .with("has_invariant", same(5))
        .into_record()
}

/// `λ given D ends.`, by the type's own lemma.
fn reads_recursively(ty: DataRef<'_>) -> Term {
    let of_type = |position: usize, field: &str| {
        let position = Term::Number(position as u64);
        Term::project(Term::project(Term::Local(0), "type").apply(position), field)
    };

    let (item, mut types) = (ty.item(), Vec::new());
    for (_, position) in type_parameters(ty) {
        types.push(position);
    }

    let at_given = |part: &str| {
        let mut term = Library::Contracts.cite(item, part).apply(Term::Local(1));
        for &position in &types {
            term = term.apply(of_type(position, "Value"));
        }
        term = term.apply(Term::Local(2));
        for &position in &types {
            term = term.apply(of_type(position, "decode").apply(Term::Local(2)));
        }
        term
    };

    ignoring(3, Term::project(at_given("unfolds"), "at"))
}

pub fn in_ring(ty: DataRef<'_>, described: &[ItemId]) -> Option<InRing> {
    let mut more_arguments = Vec::new();
    for item in statements::described_in(ty, described) {
        let (module, name) = (
            Library::Contracts.path(item.krate()),
            statements::part_name(item.path(), "Value"),
        );
        more_arguments.push((module, name));
    }
    Some(InRing {
        members: statements::Ring::of(ty)?.ids(),
        more_arguments,
    })
}
