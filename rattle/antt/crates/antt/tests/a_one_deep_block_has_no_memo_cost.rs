// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: `rw` at a nest of calls of two `mutual` functions, each of which has fired a clause. The block's calls go one constructor down, so it is one eliminator.
//! Compiled through a memo, a stuck call holds its argument twice, and the cost doubles with each level of the nest.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev mutual
  ev : ℕ → ℕ
  ev zero = zero
  ev (suc n) = od n
  od : ℕ → ℕ
  od zero = suc zero
  od (suc n) = suc (ev n)

same : (a b : ℕ) → a ≡ b → AT-A ≡ AT-B
same a b e = rw e
";

/// The steps of the elaborator and of the kernel on `same`, at a nest of `depth` calls.
fn steps(depth: usize, stack: antt_terms::StackBudget) -> (u64, u64) {
    let nest = |x: &str| format!("{}{x}{}", "ev (suc (".repeat(depth), "))".repeat(depth));
    let text = TEXT.replace("AT-A", &nest("a")).replace("AT-B", &nest("b"));
    let checked = check_file_with(&text, CheckOptions::on(stack));
    let same = (checked.decls.iter().find(|d| d.name == "same")).expect("declared");
    assert_eq!(same.status, Status::Admitted, "{same:?}");
    (same.steps.elaboration, same.steps.kernel)
}

#[test]
fn a_nest_of_16_calls_costs_at_most_three_times_one_of_8() {
    antt_terms::with_large_stack(|stack| {
        let (short, long) = (steps(8, stack), steps(16, stack));
        assert!(
            long.0 < 3 * short.0 && long.1 < 3 * short.1,
            "{long:?} steps at 16 calls, {short:?} at 8: the block is probably compiled through a memo"
        );
    });
}
