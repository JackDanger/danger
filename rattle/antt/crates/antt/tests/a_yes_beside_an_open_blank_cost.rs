// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two towers of types that are equal by unfolding, over an implicit argument that only a later argument decides. Each level names the one below twice, so the
//! comparison is short only if what held is remembered, though the unifier had to say yes at the bottom.

use antt_elab::session::{DeclReport, Status, check_file};

/// The report on `t`, with towers of `height` levels, the second over `bottom`.
fn report(height: usize, bottom: &str) -> DeclReport {
    let tower = |name: &str, bottom: &str| {
        let levels: String = (1..=height)
            .map(|k| {
                format!(
                    "abbrev {name}{k} : Type 0 → Type 0\n{name}{k} M = {name}{0} M × {name}{0} M\n\n",
                    k - 1
                )
            })
            .collect();
        format!("abbrev {name}0 : Type 0 → Type 0\n{name}0 M = {bottom}\n\n{levels}")
    };
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev Same : Type 0 → Type 0\nSame A = A\n\n{}{}\
         axiom uses : {{M : ℕ → Type 0}} → ((n : ℕ) → D{height} (M n) → E{height} (M n)) → ((n : ℕ) → M n) → ℕ\n\n\
         t : ℕ\nt = uses (λ n x. x) (λ (n : ℕ). n)\n",
        tower("D", "M → M"),
        tower("E", bottom)
    );
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        c.decls.into_iter().find(|d| d.name == "t").expect("t")
    })
}

/// The second tower's bottom names the blank bare, then under a call.
#[test]
fn what_held_beside_an_open_blank_is_not_compared_again() {
    for bottom in ["M → M", "Same M → M"] {
        let t = report(40, bottom);
        assert_eq!(t.status, Status::Admitted, "{bottom}: {:?}", t.errors);
        assert!(t.steps.elaboration < 20_000, "{bottom}: {:?}", t.steps);
    }
}

/// The towers differ at the bottom.
#[test]
fn what_differs_beside_an_open_blank_is_refused() {
    let t = report(40, "M → M → ℕ");
    assert_eq!(t.status, Status::Rejected, "{:?}", t.steps);
}
