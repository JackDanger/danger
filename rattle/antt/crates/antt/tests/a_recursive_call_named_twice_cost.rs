// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a clause that names its recursive call twice, once as a function. That function is a closure `λ x. h x`, made anew at each run of the
//! clause. Conversion must find the pair again in its record, which names both sides and their type by their nodes; else the cost doubles with each entry.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "data Bool : Type 0 where
  true false : Bool

data T : Type 0 where
  l : T
  w : T → T

data L : Type 0 where
  nil : L
  cons : Bool → L → L

abbrev pick : Bool → T → T → T
pick true a b = a
pick false a b = b

abbrev later : (Bool → T) → T
later f = f false

abbrev shaped : (Bool → T) → Bool → T
shaped f d = w (later f)

abbrev short : L → Bool → T
short nil ν = l
short (cons d Δ) ν = pick ν (shaped (short Δ) d) (short Δ ν)

abbrev written : L → Bool → T
written nil ν = l
written (cons d Δ) ν = pick ν (shaped (λ x. written Δ x) d) (written Δ ν)

abbrev carried : L → Bool → Bool → T
carried nil μ ν = l
carried (cons d Δ) μ ν = pick ν (shaped (carried Δ d) d) (carried Δ d ν)

step : (σ τ : T) → Id T σ (w τ) → Bool
step σ τ e = true

a : Bool
a = step (short (cons true REST) true) (later (short REST)) refl

b : Bool
b = step (written (cons true REST) true) (later (written REST)) refl

c : Bool
c = step (carried (cons true REST) false true) (later (carried REST true)) refl
";

/// The steps of the elaborator and of the kernel on `a`, `b` and `c`, at a list of `entries` entries behind the first.
fn steps(entries: usize, stack: antt_terms::StackBudget) -> [(u64, u64); 3] {
    let (open, close) = ("(cons true ".repeat(entries), ")".repeat(entries));
    let text = TEXT.replace("REST", &format!("{open}nil{close}"));
    let checked = check_file_with(&text, CheckOptions::on(stack));
    ["a", "b", "c"].map(|name| {
        let it = (checked.decls.iter().find(|d| d.name == name)).expect("declared");
        assert_eq!(it.status, Status::Admitted, "{it:?}");
        (it.steps.elaboration, it.steps.kernel)
    })
}

#[test]
fn twenty_entries_cost_at_most_six_times_ten() {
    antt_terms::with_large_stack(|stack| {
        let (short, long) = (steps(10, stack), steps(20, stack));
        assert!(
            (short.iter().zip(&long)).all(|(s, l)| l.0 < 6 * s.0 && l.1 < 6 * s.1),
            "steps (elaboration, kernel) of a, b, c: {long:?} at 20 entries, {short:?} at 10: two functions are compared anew at each level"
        );
    });
}

/// The same under a dimension, where the evaluator must remember the call too.
#[test]
fn a_call_named_twice_under_a_dimension_does_not_double() {
    let steps = |entries: usize, stack: antt_terms::StackBudget| {
        let list = format!(
            "{}nil{}",
            "(cons true ".repeat(entries),
            ")".repeat(entries)
        );
        let text = format!(
            "{}
abbrev same : T → T → T
same l b = b
same (w a) b = b

abbrev twice : L → T → T
twice nil a = a
twice (cons d Δ) a = same (twice Δ l) (twice Δ a)

under : (y : T) (P : T → Type 0) → (i : 𝕀) → P l → P (twice {list} l)
under y P i h = h
",
            TEXT.replace("REST", "nil")
        );
        let checked = check_file_with(&text, CheckOptions::on(stack));
        let it = (checked.decls.iter().find(|d| d.name == "under")).expect("declared");
        assert_eq!(it.status, Status::Admitted, "{it:?}");
        (it.steps.elaboration, it.steps.kernel)
    };
    antt_terms::with_large_stack(move |stack| {
        let (short, long) = (steps(8, stack), steps(16, stack));
        assert!(
            long.0 < 3 * short.0 && long.1 < 3 * short.1,
            "steps (elaboration, kernel): {long:?} at 16 entries, {short:?} at 8"
        );
    });
}
