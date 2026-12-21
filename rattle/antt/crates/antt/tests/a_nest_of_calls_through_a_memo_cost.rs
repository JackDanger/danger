// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: two spellings of a nest of stuck calls, of a function that recurses through `ℕ.rec_below`. A stuck call holds its argument twice, as what is eliminated and in the
//! memo, whose type is stuck too. Conversion must find the memo's judgment again in its record; else the cost doubles with each level of the nest. With it the cost grows about as the cube.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev h : ℕ → ℕ
h zero = zero
h (suc zero) = zero
h (suc (suc n)) = h n

same : (a : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ LEFT | i = 1 ↦ RIGHT ]
same a = λ _. RIGHT
";

/// The steps of the elaborator and of the kernel on `same`, at a nest of `depth` calls.
fn steps(depth: usize, stack: antt_terms::StackBudget) -> (u64, u64) {
    let nest = |open: &str, close: &str| format!("{}a{}", open.repeat(depth), close.repeat(depth));
    let text =
        (TEXT.replace("LEFT", &nest("h (suc (suc (", ")))"))).replace("RIGHT", &nest("h (", ")"));
    let checked = check_file_with(&text, CheckOptions::on(stack));
    let same = (checked.decls.iter().find(|d| d.name == "same")).expect("declared");
    assert_eq!(same.status, Status::Admitted, "{same:?}");
    (same.steps.elaboration, same.steps.kernel)
}

#[test]
fn a_nest_of_24_calls_costs_at_most_five_times_one_of_12() {
    antt_terms::with_large_stack(|stack| {
        let (short, long) = (steps(12, stack), steps(24, stack));
        assert!(
            long.0 < 5 * short.0 && long.1 < 5 * short.1,
            "{long:?} steps at 24 calls, {short:?} at 12: the memo is compared anew at each level"
        );
    });
}
