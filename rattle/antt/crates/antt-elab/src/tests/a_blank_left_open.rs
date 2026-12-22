// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a blank that is left open costs under a chain of hypotheses that share a state.

use crate::session::{CheckOptions, Checked, Status, check_file_with};

/// A chain of hypotheses over a state that each step mentions twice, so that the type of the k-th is a small graph and a tree of 2 ^ k.
const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tr : Type 0 where
  leaf : ℕ → Tr
  node : Tr → Tr → Tr

data P : Tr → Type 0 where
  mkP : (s : Tr) → P s

record One : Type 0 where

abbrev Named : Type 0
Named = One

abbrev Fam : ℕ → Type 0
Fam zero = One
Fam (suc n) = ℕ

abbrev Line : Type 1
Line = (i : 𝕀) → Type 0 [ i = 0 ↦ One | i = 1 ↦ ℕ ]

Sealed : Type 0
Sealed = One

Sealed-family : ℕ → Type 0
Sealed-family zero = One
Sealed-family (suc n) = ℕ

both : ℕ → ℕ → ℕ
both a b = a

take : (A : Type 0) → A → ℕ
take A a = zero

partial : (i : 𝕀) → (ℕ → [ i = 0 ] → One) → ℕ
partial i f = zero

keep : {A B : Type 0} → A → B → B
keep a b = b

data Q : Type 0 → Type 1 where
  mkQ : (A : Type 0) → Q A

late : {B : Type 0} → B → Q B → ℕ
late b q = zero

late0 : {B : 𝕀 → Type 0} → B 0 → ((i : 𝕀) → Q (B i)) → ℕ
late0 b q = zero

late1 : {B : 𝕀 → Type 0} → B 1 → ((i : 𝕀) → Q (B i)) → ℕ
late1 b q = zero

under : (i : 𝕀) {B : Type 0} → ([ i = 0 ] → B) → Q B → ℕ
under i b q = zero

under-φ : (φ : 𝔽) {B : Type 0} → ([ φ ] → B) → Q B → ℕ
under-φ φ b q = zero

family : (B : ℕ → Type 0) → ((x : ℕ) → B x → ℕ) → ℕ
family B f = zero

abbrev Tel : ℕ → Tr → Type 0
Tel zero s = ℕ
Tel (suc n) s = P s → Tel n (node s s)

";

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{PRELUDE}{src}");
    antt_terms::with_large_stack(move |stack| f(&check_file_with(&src, CheckOptions::on(stack))))
}

fn status(c: &Checked, name: &str) -> Status {
    c.decls.iter().find(|d| d.name == name).expect(name).status
}

/// `t = λ k p s h₁ … h_depth. body`
fn under_a_chain(depth: usize, body: &str) -> String {
    let number = (0..depth).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let hypotheses: Vec<String> = (1..=depth).map(|i| format!("h{i}")).collect();
    format!(
        "t : (k : ℕ) (p : Line) (s : Tr) → Tel {number} s\nt = λ k p s {}. {body}\n",
        hypotheses.join(" ")
    )
}

/// A blank left open under 26 hypotheses is reported as unsolved and does not meet the step limit: neither the look for a type with one element
/// nor the print of the blank's type may walk the hypotheses' types as trees.
// (not in the audit build: its questions use the declaration's steps)
#[test]
fn a_blank_left_open_under_a_chain_of_hypotheses_is_told() {
    for body in [
        "take ℕ _",
        "take (Fam (suc zero)) _",
        "take (Fam k) _",
        "family _ (λ x b. zero)",
        "keep _ zero",
        "take Sealed _",
        "take (Sealed-family k) _",
        "take (ℕ × One) _",
        "take (Sealed × One) _",
        "late1 _ (λ i. mkQ (p i))",
        "partial 0 _",
    ] {
        with(&under_a_chain(26, body), move |c| {
            assert_eq!(status(c, "t"), Status::Unsolved, "{body}");
        });
    }
}

/// Blanks at a type with one element, by the ways in which they come to that type.
const WITH_ONE_ELEMENT: [&str; 7] = [
    "take One _",
    "take Named _",
    "take (ℕ → One) _",
    "take (One × One) _",
    "take (Fam zero) _",
    "take (p 0) _",
    "late0 _ (λ i. mkQ (p i))",
];

/// A blank at a type with one element is solved under 26 hypotheses too, and the text does not meet the step limit: to solve it, the blank's
/// context is entered three times, and none of the three may evaluate the chain's types, which nothing reads.
// (not in the audit build: its questions use the declaration's steps)
#[test]
fn a_blank_with_one_element_is_solved_under_a_chain_of_hypotheses() {
    for body in WITH_ONE_ELEMENT {
        with(&under_a_chain(26, body), move |c| {
            assert_eq!(status(c, "t"), Status::Admitted, "{body}");
        });
    }
}

/// A blank at a type with one element is solved, however it comes to that type, and its twin at another type is not.
#[test]
fn a_blank_at_a_type_with_one_element_is_still_solved() {
    for body in WITH_ONE_ELEMENT {
        with(&under_a_chain(3, body), move |c| {
            assert_eq!(status(c, "t"), Status::Admitted, "{body}");
        });
    }
    for body in [
        "take (ℕ × One) _",
        "take (p 1) _",
        "late1 _ (λ i. mkQ (p i))",
    ] {
        with(&under_a_chain(3, body), move |c| {
            assert_eq!(status(c, "t"), Status::Unsolved, "{body}");
        });
    }
    for text in [
        // (where `i = 0`, `x` is `One` by the boundary in its type)
        "u : (i : 𝕀) (x : Type 0 [ i = 0 ↦ One ]) → ℕ\nu i x = under i _ (mkQ x)\n",
        // (under the face the composite is `One`)
        "u : (φ : 𝔽) → ℕ\nu φ = under-φ φ _ (mkQ (hcom 0 1 One [ φ ↦ j. One ]))\n",
    ] {
        with(text, move |c| {
            assert_eq!(status(c, "u"), Status::Admitted, "{text}")
        });
    }
    // (`x`'s type is read at the walk, and mentions `i`)
    let read_at_the_walk = "u : (i : 𝕀) (x : Type 0 [ i = 0 ↦ One ]) → ℕ\nu i x = late _ (mkQ x)\n";
    with(read_at_the_walk, |c| {
        assert_eq!(status(c, "u"), Status::Unsolved)
    });
    let a_dimension = "u : (i : 𝕀) (p : Line) → ℕ\nu i p = take (p i) _\n";
    with(a_dimension, |c| {
        assert_eq!(status(c, "u"), Status::Unsolved)
    });
}

/// What is reported of a blank is read through what was solved after the blank was made.
#[test]
fn a_blanks_type_is_printed_through_what_was_solved_later() {
    with(&under_a_chain(1, "late1 _ (λ i. mkQ (p i))"), |c| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        let o = &t.obligations[0];
        assert!(!o.ty.glued.contains('?'), "{}", o.ty.glued);
        assert!(
            !o.decided_by[0].slot_type.glued.contains('?'),
            "{}",
            o.decided_by[0].slot_type.glued
        );
    });
}

/// Open blanks under many binders cost no more than the product of the two numbers, which is what their types take to tell.
#[test]
fn open_blanks_under_many_binders_cost_their_product_at_most() {
    super::growth::grows_less_than(20, [250, 1_000], Status::Unsolved, |n| {
        let names = Vec::from_iter((0..n).map(|i| format!("x{i}")));
        let body = (0..n / 10).fold("zero".to_string(), |b, _| format!("both (take ℕ _) ({b})"));
        format!(
            "{PRELUDE}u : {}ℕ\nu {} = {body}\n",
            "ℕ → ".repeat(n),
            names.join(" ")
        )
    });
}

/// To enter a context counts no step of its own: at a hypothesis whose type is a variable, where evaluation counts none, a blank that is solved
/// pays under three steps a binder in all, though its context is entered three times.
// (not in the audit build: its questions use the declaration's steps)
#[test]
fn entering_a_context_counts_no_step_of_its_own() {
    const BLANKS: u64 = 300;
    const HYPOTHESES: u64 = 300;
    let arrows = "A → ".repeat(HYPOTHESES as usize);
    let names: Vec<String> = (0..HYPOTHESES).map(|i| format!("x{i}")).collect();
    let body = (0..BLANKS).fold("zero".to_string(), |b, _| {
        format!("both (take One _) ({b})")
    });
    let src = format!(
        "u : (A : Type 0) → {arrows}ℕ\nu A {} = {body}\n",
        names.join(" ")
    );
    with(&src, |c| {
        let u = c.decls.iter().find(|d| d.name == "u").expect("u");
        assert_eq!(u.status, Status::Admitted);
        assert!(
            u.steps.elaboration < 3 * BLANKS * HYPOTHESES,
            "{}",
            u.steps.elaboration
        );
    });
}
