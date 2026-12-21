// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A declaration in a `mod _` block is elaborated under the block's parameters, which are bound as the first entries of its
//! context, once.

use antt_elab::session::{Status, check_file};

/// The elaboration steps of `g`, which mentions none of the `parameters` of the block that it stands in.
fn steps_under(parameters: usize) -> u64 {
    let header: Vec<String> = (0..parameters)
        .map(|i| format!("(a{i} : F zero)"))
        .collect();
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

F : ℕ → Type 0
F n = ℕ

mod _ {} where
  g : ℕ
  g = zero
",
        header.join(" ")
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        let g = (checked.decls.iter())
            .find(|d| d.name == "g")
            .expect("the text declares it");
        assert_eq!(g.status, Status::Admitted);
        g.steps.elaboration
    })
}

/// A parameter's type is read once for the declaration, in some sixteen steps: a second reading shows.
#[test]
fn a_parameter_whose_type_has_no_blank_is_bound_once() {
    let a_parameter = (steps_under(200) - steps_under(100)) / 100;
    assert!(a_parameter < 25, "{a_parameter} steps for each parameter");
}
