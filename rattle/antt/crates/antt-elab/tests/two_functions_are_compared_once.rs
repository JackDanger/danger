// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call with more arguments than its body has λs goes through the call that the λs take.
//!
//! The shape of a proof. `own T1 x` and `own T2 x` differ in a field that `own` never reads, so their cases are
//! compared. The same two functions are met again at each place of a row, each time on another variable, and under a dimension.

use antt_elab::session::{Status, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Big : Type 0 where
  leaf : ℕ → Big
  b0 b1 b2 b3 : Big → Big → Big

data F : Type 0 where
  at : ℕ → F
  and : F → F → F
  ex : (Big → F) → F

record R : Type 0 where
  shown : ℕ → F
  hidden : ℕ

mod _ (T : R) where
  abbrev layer : F → F → F → F → F
  layer a b c d = and (and (T.shown zero) a) (and (and (T.shown zero) b) (and (and (T.shown zero) c) (and (T.shown zero) d)))

  abbrev c : F
  c = T.shown (suc zero)

  abbrev own : Big → F
  own (leaf x) = T.shown x
  own (b0 x y) = layer (own x) (own y) c c
  own (b1 x y) = layer c (own x) (own y) c
  own (b2 x y) = layer c c (own x) (own y)
  own (b3 x y) = layer (own y) c c (own x)

abbrev T1 : R
T1 = record { shown = λ k. at k; hidden = zero }

abbrev T2 : R
T2 = record { shown = λ k. SHOWN; hidden = suc zero }

";

/// The verdict on a row of `places` places at `T1` against the row at `T2`, and the kernel's steps.
fn checked(places: usize, shown: &'static str) -> (Status, u64) {
    antt_terms::with_large_stack(move |stack| {
        let number = |n| format!("({}zero{})", "suc (".repeat(n), ")".repeat(n));
        let row: String = (0..places)
            .map(|k| format!("and (ex (λ x. and (own T x) (at {}))) (", number(k)))
            .collect();
        let text = format!(
            "{}abbrev row : R → F\nrow T = {row}at zero{}\n\nt : (i : 𝕀) (P : F → Type 0) → P (row T1) → P (row T2)\nt i P p = p\n",
            HEAD.replace("SHOWN", shown),
            ")".repeat(places)
        );
        let checked = check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        (t.status, t.steps.kernel)
    })
}

/// With the eliminator made anew at each place, each place costs what the first does.
#[test]
fn a_further_place_costs_little() {
    let (one, nine) = (checked(1, "at k"), checked(9, "at k"));
    assert_eq!((one.0, nine.0), (Status::Admitted, Status::Admitted));
    assert!(nine.1 < 3 * one.1, "{one:?} at one place, {nine:?} at nine");
}

#[test]
fn functions_that_differ_are_told_apart() {
    assert_eq!(checked(3, "at (suc k)").0, Status::Rejected);
}
