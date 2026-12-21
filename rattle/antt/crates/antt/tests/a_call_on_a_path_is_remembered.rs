// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call is remembered whatever the forms of its arguments: here one is a path.

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  yes no : B

abbrev both : B → B → B
both yes b = b
both no b = no

abbrev Loop : Type 0
Loop = (i : 𝕀) → B [ i = 0 ↦ yes | i = 1 ↦ yes ]

abbrev twice : ℕ → Loop → B
twice zero p = p 0
twice (suc n) p = both (twice n p) (twice n p)

";

/// The kernel's steps for a recursion of the given depth that hands a path on, twice at each level.
fn steps(depth: usize) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let number = format!("{}zero{}", "(suc ".repeat(depth), ")".repeat(depth));
        let text = format!("{HEAD}t : Id B (twice {number} (λ i. yes)) yes\nt = refl\n");
        let checked = antt_elab::session::check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        t.steps.kernel
    })
}

#[test]
fn twice_the_depth_costs_about_twice_as_much() {
    let (small, large) = (steps(8), steps(16));
    assert!(large < 4 * small, "{small} at 8, {large} at 16");
}
