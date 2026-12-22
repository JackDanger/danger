// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two calls of one definition whose spines are apart on sight get no attempt on their arguments.
//!
//! The text is the cut of a shape that a borrow checker printed. A state is a list of cells, read by `rd` and
//! written by `wr`. Each level binds a `γ`, writes it into one field of cell 2 and into another field of cell 3, and asks that the
//! two fields agree, which `refl` proves. A `let` names each state, so the proof's term grows with its levels.
//!
//! `refl` has `(rd 2 w).due` compared with `(rd 3 w).name`. Unfolded a little, those are `(hd (tl (tl w))).due` and
//! `(hd (tl (tl (tl w)))).name`: one head, so conversion tries the two spines. Walked from the left, that compares `tl (tl w)` with
//! `tl (tl (tl w))`, which descends through every state down to the first before it fails; and only then are `.due` and `.name` seen
//! to differ. So each level cost as much as all the levels before it.

use antt_elab::session::{Status, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Unit : Type 0 where
  tt : Unit

record Cell : Type 0 where
  due : ℕ
  name : ℕ

data St : Type 0 where
  [] : St
  ◌∷◌ : Cell → St → St

infixr 5 ◌∷◌
infix 4 ◌≡◌

abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} = λ i. x

abbrev tl : St → St
tl [] = []
tl (x ∷ xs) = xs

abbrev hd : St → Cell
hd [] = record { due = zero ; name = zero }
hd (x ∷ xs) = x

abbrev rd : ℕ → St → Cell
rd zero u = hd u
rd (suc n) u = rd n (tl u)

abbrev wr : ℕ → Cell → St → St
wr zero c u = c ∷ tl u
wr (suc n) c u = hd u ∷ wr n c (tl u)

abbrev two : ℕ
two = suc (suc zero)

abbrev three : ℕ
three = suc two

abbrev step : ℕ → St → St
step γ u = wr two (record { due = γ ; name = (rd two u).name }) (wr three (record { due = (rd three u).due ; name = γ }) u)

abbrev both : (St → Type 0) → St → Type 0
both Ψ w = ((rd two w).due ≡ (rd three w).name) × Ψ w

abbrev at : ℕ → St → Type 0
at zero u = Unit
at (suc n) u = (γ : ℕ) → both (at n) (step γ u)

";

/// The elaboration steps and the kernel's of the proof at `levels` levels, which is admitted.
fn proof(levels: usize) -> (u64, u64) {
    let mut body = String::from("tt");
    for i in (1..=levels).rev() {
        let before = if i == 1 {
            String::from("u")
        } else {
            format!("w{}", i - 1)
        };
        body = format!(
            "λ γ{i}. let w{i} : St = step γ{i} {before} in (refl {{x = (rd two w{i}).due}}, {body})"
        );
    }
    let src = format!(
        "{HEAD}goal : (u : St) → at {}zero{} u\ngoal u = {body}\n",
        "(suc ".repeat(levels),
        ")".repeat(levels)
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&src, stack);
        let goal = (checked.decls.iter())
            .find(|d| d.name == "goal")
            .expect("the text declares it");
        assert_eq!(goal.status, Status::Admitted, "{:?}", goal.errors);
        (goal.steps.elaboration, goal.steps.kernel)
    })
}

/// Twice the levels take less than two and a half times the steps, in elaboration and in the kernel.
#[test]
fn a_level_costs_the_same_however_many_lie_before_it() {
    let [(e1, k1), (e2, k2), (e3, k3)] = [32, 64, 128].map(proof);
    assert!(2 * e2 < 5 * e1 && 2 * e3 < 5 * e2, "{e1}, {e2}, {e3}");
    assert!(2 * k2 < 5 * k1 && 2 * k3 < 5 * k2, "{k1}, {k2}, {k3}");
}
