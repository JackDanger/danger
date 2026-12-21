// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a refusal of the kernel's points in a core text, and what it says.

use crate::session::kernel::core_session;
use antt_terms::{ErrorKind, StackBudget};
use antt_text::{FrontError, FrontErrorKind};

fn refused(src: &str) -> FrontError {
    let said = core_session(StackBudget::UNLIMITED).load(src);
    said.err().unwrap_or_else(|| panic!("accepted:\n{src}"))
}

fn rejection(src: &str) -> (FrontErrorKind, String) {
    let e = refused(src);
    (e.kind, e.message)
}

#[test]
fn a_refusal_points_at_the_term_that_is_at_fault() {
    let e = refused("A : Type 1\nA = Type 0\n\nU : Type 0\nU = Type 0\n");
    assert_eq!(e.kind, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert_eq!(e.pos, Some((5, 5)));
    let e = refused(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\none : ℕ\none = suc zero\n\nbad : ℕ\nbad = suc (one one)\n",
    );
    assert_eq!(e.kind, FrontErrorKind::Kernel(ErrorKind::ExpectedFunction));
    assert!(e.pos >= Some((9, 7)), "{e}");
}

/// A later component of a `×` names the fields as core text does, never by bare numerals.
#[test]
fn a_refusal_names_numbered_fields_as_the_text_does() {
    let (k, msg) = rejection(
        "Bad : (F : Type 0 → Type 0) → Type 1\nBad = λ F. (A : Type 0) × (a : F A) × F a\n",
    );
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert!(msg.contains("`\"1\"` has type `F \"0\"`"), "{msg}");
}

/// `Bin` is an item of the same text, and its `zero` makes ℕ's print by its sort.
#[test]
fn a_refusal_writes_a_shared_name_by_its_sort() {
    let (k, msg) = rejection(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         data Bin : Type 0 where\n  zero : Bin\n  twice : Bin → Bin\n\n\
         f : ℕ → ℕ\nf = λ n. n\nz : Bin\nz = f ℕ.zero\n",
    );
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert!(msg.contains("`f ℕ.zero` has type `ℕ`"), "{msg}");
}

/// A kernel refusal names variables as the text does, and alike in each term that it shows.
#[test]
fn a_refusal_names_each_variable_once_and_as_the_text_does() {
    let head = "data N : Type 0 where\n  z : N\n\ndata P (m : N) (n : N) : Type 0 where\n\ny : N\ny = z\n\n";
    let text = "t : (a : N) → (b : N) → P a a → P b b\nt = λ x x q. q\n";
    let (_, msg) = rejection(&format!("{head}{text}"));
    assert!(msg.contains("has type `P x' x'`"), "{msg}");
    let text = "t : (a : N) → N → P a a → P a y\nt = λ x _ q. q\n";
    let (_, msg) = rejection(&format!("{head}{text}"));
    assert!(msg.contains("has type `P x x`"), "{msg}");
    let text = "t : (a : N) → P a a → P a y\nt = λ y q. q\n";
    let (_, msg) = rejection(&format!("{head}{text}"));
    assert!(
        msg.contains("`P y' y'`") && msg.contains("`P y' y`"),
        "{msg}"
    );
    let text =
        "t : (i : 𝕀) → (a : 𝕀 → N) → Ext (i. N) [i = 0 ↦ a i@1]\nt = λ (i : 𝕀). λ a. ⟨i⟩ a i\n";
    let (_, msg) = rejection(&format!("{head}{text}"));
    assert!(msg.contains("`a 0` versus `a i`"), "{msg}");
}

/// The refusal of a data declaration names the declaration's own constructors, which nothing holds any more once it
/// is refused.
#[test]
fn a_refused_data_declarations_own_names_are_printed() {
    let (kind, said) = rejection(
        "data T : Type 0 where\n  a : T\n  b : T\n  sq : (i : 𝕀) → (j : 𝕀) → T [i = 0 ↦ a | j = 0 ↦ b]\n",
    );
    assert_eq!(
        kind,
        FrontErrorKind::Kernel(ErrorKind::BoundaryMismatch),
        "{said}"
    );
    assert!(said.contains("`a` versus `b`"), "{said}");
}
