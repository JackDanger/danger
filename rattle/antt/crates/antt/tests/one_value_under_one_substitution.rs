// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value is not walked as a tree because a substitution is pending on it.

use antt_elab::session::{DeclReport, Status, check_file};

/// The report on `t`, whose text stands after ℕ's declaration.
fn report(t: String) -> DeclReport {
    let text = format!("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{t}");
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        checked
            .decls
            .into_iter()
            .find(|d| d.name == "t")
            .expect("t")
    })
}

/// The kernel's steps on `t`, which is admitted.
fn steps(t: String) -> u64 {
    let t = report(t);
    assert_eq!(t.status, Status::Admitted, "{t:?}");
    t.steps.kernel
}

fn nest(depth: usize, at: &str) -> String {
    format!("{}{at}{}", "g (".repeat(depth), ")".repeat(depth))
}

/// `uses` pairs of types whose boundaries read one composition on its face.
#[test]
fn both_sides_under_one_substitution() {
    let cost = |depth, uses: usize| {
        let side = "(i : 𝕀) → (ℕ [ m = 0 ↦ H zero ])";
        let each = |k| format!("  let c{k} : ({side}) → {side} = λ s. s in\n");
        steps(format!(
            "t : (g q : ℕ → ℕ) (x : 𝕀 → ℕ) (m : 𝕀) → ℕ\nt g q x m =\n  let H : ℕ → ℕ = hcom 0 1 (let e : ℕ = {} in λ y. q e) \
             [ m = 0 ↦ k. let e : ℕ = {} in λ y. q e ] in\n{}  zero\n",
            nest(depth, "x 0"),
            nest(depth, "x k"),
            (0..uses).map(each).collect::<String>()
        ))
    };
    let (small, large) = (cost(50, 10), cost(100, 20));
    assert!(2 * large < 5 * small, "kernel steps: {small}, {large}");
}

/// Two transports along one line, written apart. The line holds a call that names its argument twice, `depth` deep.
#[test]
fn a_call_made_outside_the_line() {
    let cost = |depth| {
        let e = format!(
            "{}x{}",
            "((λ (y : ℕ). c y y) ".repeat(depth),
            ")".repeat(depth)
        );
        let along = |f| {
            format!(
                "{f} : (T : ℕ → Type 0) (w : ℕ → 𝕀 → ℕ) (e : ℕ) → T (w e 0) → T (w e 1)\n{f} T w e t = coe 0 1 (k. T (w e k)) t\n\n"
            )
        };
        steps(format!(
            "c : ℕ → ℕ → ℕ\nc zero y = y\nc (suc a) y = suc (c a y)\n\n{}{}\
             t : (T : ℕ → Type 0) (w : ℕ → 𝕀 → ℕ) (x : ℕ) (a : T (w {e} 0)) → Path (T (w {e} 1)) (L T w {e} a) (M T w {e} a)\n\
             unfolding L M\nt T w x a = λ _. L T w {e} a\n",
            along("L"),
            along("M")
        ))
    };
    let (small, large) = (cost(8), cost(16));
    assert!(2 * large < 5 * small, "kernel steps: {small}, {large}");
}

/// A composition's tube at its end, against the same term written there. Each level names its argument twice.
#[test]
fn one_side_under_a_substitution() {
    let cost = |depth| {
        let e = |x| {
            let open = "((λ (y : ℕ). g y y) ".repeat(depth);
            format!("{open}(x {x}){}", ")".repeat(depth))
        };
        steps(format!(
            "t : (g : ℕ → ℕ → ℕ) (x : 𝕀 → ℕ) (m : 𝕀) → ℕ\nt g x m =\n  let H : ℕ = hcom 0 1 {} [ m = 0 ↦ k. {} ] in\n  \
             let c : (ℕ [ m = 0 ↦ H ]) → (ℕ [ m = 0 ↦ {} ]) = λ s. s in\n  zero\n",
            e("0"),
            e("k"),
            e("1")
        ))
    };
    let (small, large) = (cost(20), cost(40));
    assert!(2 * large < 5 * small, "kernel steps: {small}, {large}");
}

/// `p j` under the tube's substitution is `a` where `j = 0`. What it came to there is not taken where `j` is free.
#[test]
fn what_a_substitution_came_to_under_a_face_stays_there() {
    let status = |face: &str| {
        let same = |name, face| {
            format!("  let {name} : (ℕ [ {face} ↦ H ]) → (ℕ [ {face} ↦ g (x 1) a ]) = λ s. s in\n")
        };
        report(format!(
            "t : (g : ℕ → ℕ → ℕ) (x : 𝕀 → ℕ) (a b : ℕ) (p : Path ℕ a b) (m j : 𝕀) → ℕ\nt g x a b p m j =\n  \
             let H : ℕ = hcom 0 1 (g (x 0) (p j)) [ m = 0 ↦ k. g (x k) (p j) ] in\n{}{}  zero\n",
            same("c", "m = 0 ∧ j = 0"),
            same("d", face)
        ))
        .status
    };
    assert_eq!(status("j = 0 ∧ m = 0"), Status::Admitted);
    assert_eq!(status("m = 0"), Status::Rejected);
}
