// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blank that stands for a type is solved without a check of that type, where its formers say its universe.

use antt_elab::session::{DeclReport, Status, check_file};

/// The report on `u`, in which `{A : Type level}` is solved by `found`. To check `Big zero` is costly: the type of its argument takes 4,000 steps to compute.
fn report(found: &str, level: u32) -> DeclReport {
    let far = format!("{}zero{}", "suc (".repeat(1000), ")".repeat(1000));
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         abbrev Far : ℕ → Type 0\nFar zero = ℕ\nFar (suc n) = Far n\n\n\
         abbrev far : ℕ\nfar = {far}\n\n\
         data Big (n : Far far) : Type 0 where\n  big : Big n\n\n\
         abbrev both : {{A : Type {level}}} {{B : Type 0}} → A × B → ℕ\nboth p = zero\n\n\
         abbrev Two : ℕ → Type 0\nTwo b = ({found}) × ℕ\n\n\
         u : (b : ℕ) → Two b → ℕ\nu b x = suc (both x)\n"
    );
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        c.decls.into_iter().find(|d| d.name == "u").expect("u")
    })
}

const FOUND: [&str; 2] = [
    "Big zero",
    "elim b as (λ _. Type 0) [ zero ↦ Big zero | suc m ↦ ℕ ]",
];

#[test]
fn the_formers_say_the_universe() {
    for found in FOUND {
        let u = report(found, 0);
        assert_eq!(u.status, Status::Admitted, "{:?}", u.errors);
        assert!(u.steps.elaboration < 500, "{found}: {:?}", u.steps);
    }
}

#[test]
fn another_universe_is_refused() {
    for found in FOUND {
        assert_eq!(report(found, 1).status, Status::Rejected, "{found}");
    }
}
