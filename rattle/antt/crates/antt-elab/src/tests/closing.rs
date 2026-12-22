// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `rw L`, `rw⁻¹ L` and `simp L` with no last term: what is left is closed by reflexivity (spec §4.13).

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{BASE}{src}");
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

fn admitted(c: &Checked, names: &[&str]) {
    for n in names {
        let (status, _, said) = verdict(c, n);
        assert_eq!(status, Status::Admitted, "{n}: {said}");
    }
}

const BASE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

"#;

/// With no last term the three close what they leave, where its two sides convert. The term is that of the same call with `refl`.
#[test]
fn what_is_left_holds_by_reflexivity() {
    let src = r#"by-rw : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
by-rw f k = rw +-zero

by-rw-with-refl : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
by-rw-with-refl f k = rw +-zero refl

by-a-list : (f : ℕ → ℕ) (k m : ℕ) → k ≡ m → f (k + zero) ≡ f m
by-a-list f k m e = rw (+-zero, e)

the-other-way : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)
the-other-way f k = rw⁻¹ (← +-zero)

by-simp : (f : ℕ → ℕ) (k : ℕ) → f (k + zero + zero) ≡ f k
by-simp f k = simp +-zero

-- what is left computes
computes : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f (zero + k)
computes f k = rw +-zero

-- among other arguments the call stands in parentheses
among : (tr : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) (k : ℕ) → k + zero + zero ≡ k
among tr k = tr (k + zero + zero) (k + zero) k (rw +-zero) (simp +-zero)
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "by-rw",
                "by-rw-with-refl",
                "by-a-list",
                "the-other-way",
                "by-simp",
                "computes",
                "among",
            ],
        );
    });
}

/// What is left does not hold so: the refusal shows it.
#[test]
fn what_is_left_is_shown() {
    let src = r#"two-sides : (f : ℕ → ℕ) (k m : ℕ) → f (k + zero) ≡ f m
two-sides f k m = rw +-zero

by-simp : (f : ℕ → ℕ) (k m : ℕ) → f (k + zero) ≡ f m
by-simp f k m = simp +-zero

no-path : (P : ℕ → Type 0) (k : ℕ) → P k → P (k + zero)
no-path P k h = rw +-zero
"#;
    with(src, |c| {
        for (n, kw, left) in [
            ("two-sides", "rw", "f k ≡ f m"),
            ("by-simp", "simp", "f k ≡ f m"),
            ("no-path", "rw", "P k"),
        ] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {said}"
            );
            assert!(
                said.contains(&format!("`{kw}` has no last argument")) && said.contains(left),
                "{n}: {said}"
            );
        }
    });
}

/// The other shapes are read as they were.
#[test]
fn the_other_shapes_stand() {
    let src = r#"at-a-hypothesis : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k
at-a-hypothesis P k h = rw +-zero at h

with-a-term : (P : ℕ → Type 0) (k : ℕ) → P k → P (k + zero)
with-a-term P k h = rw +-zero h

simp-at : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k
simp-at P k h = simp +-zero at h
"#;
    with(src, |c| {
        admitted(c, &["at-a-hypothesis", "with-a-term", "simp-at"])
    });
}

/// Where nothing supplies a type, the refusal says of a call what is true of it: one that took its list alone was not given too much,
/// and one that took a last term may have taken what was meant for the text around it.
#[test]
fn where_there_is_no_goal() {
    let src = r#"the-list-alone : (k : ℕ) → k + zero ≡ k
the-list-alone k = let q = rw +-zero in q

with-a-term : (k : ℕ) → k + zero ≡ k
with-a-term k = let q = rw +-zero refl in q
"#;
    with(src, |c| {
        let (status, kind, said) = verdict(c, "the-list-alone");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::CannotInfer)),
            "{said}"
        );
        assert!(
            said.contains("can only be checked against a known type")
                && !said.contains("is it given more")
                && !said.contains("this one took"),
            "{said}"
        );
        let (status, kind, said) = verdict(c, "with-a-term");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::CannotInfer)),
            "{said}"
        );
        assert!(said.contains("this one took 2"), "{said}");
    });
}

/// (Beside the point of this file.) The refusal of an ill-typed motive advises to move a hypothesis into the goal
/// only where it is the goal that is rewritten.
#[test]
fn the_advice_for_an_ill_typed_motive_fits_the_form() {
    let src = r#"at-h : (W : ℕ → Type 0) (Q : (n : ℕ) → W n → Type 0) (a b : ℕ) (v : W a) → a ≡ b → Q a v → ℕ
at-h W Q a b v e h = let r = rw e at h in zero

the-goal : (W : ℕ → Type 0) (Q : (n : ℕ) → W n → Type 0) (a b : ℕ) (v : W a) → a ≡ b → ℕ → Q a v
the-goal W Q a b v e n = rw e ?
"#;
    with(src, |c| {
        for (n, moves) in [("at-h", false), ("the-goal", true)] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
                "{n}: {said}"
            );
            assert_eq!(
                said.contains("move it into the goal through a typed"),
                moves,
                "{n}: {said}"
            );
        }
    });
}
