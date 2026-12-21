// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A guard for the cost of matches §6.5's "what does this entry's type mention" question
//! (matches §6.5): at every split the
//! clause compiler asks it of every context entry, and the first build answered it up to
//! CONVERSION — re-evaluating the type with the variable replaced and comparing — which costs a
//! full comparison of the type whenever the answer is yes (the cubical port's Hopf module: 10⁷
//! elaboration steps for kernel checks of 10³). Now occurrence in the read-back answers it where
//! only a motive's telescope depends on the answer, and the exact test runs only where pinning
//! does. The programs are the performance note's lib-free family: `Tₖ A B = (l : Tₖ₋₁ B B) ×
//! Tₖ₋₁ A B`, whose normal form doubles per level, standing as the type of an argument BESIDE a
//! match (`s`: the Σ itself; `u`: inside a `List`, a data-typed entry the pinned set must not
//! read the parameters of). Measured: 600 and 706 elaboration steps at every k
//! (kernel 214 / 254) where the exact test took 913 / 5,713 / 328,273 at k = 4 / 8 / 14. The
//! guard checks k = 4, 8, 12: the counts must not grow with k (slack for small drift), and k = 12
//! must stay under a bound twenty times today's — the old growth was ×4 per two levels.

use antt_elab::session::{Status, check_file};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

abbrev T0 : Type 0 → Type 0 → Type 0
T0 A B = (b : B) × A
";

fn program(k: usize) -> String {
    let mut s = String::from(PRELUDE);
    for i in 1..=k {
        s.push_str(&format!(
            "abbrev T{i} : Type 0 → Type 0 → Type 0\nT{i} A B = (l : T{p} B B) × T{p} A B\n",
            p = i - 1
        ));
    }
    s.push_str(&format!(
        "\nabbrev s : (A : Type 0) → ℕ → T{k} A ℕ → ℕ\ns A zero t = zero\ns A (suc n) t = n\n\nabbrev u : (A : Type 0) → ℕ → List (T{k} A ℕ) → ℕ\nu A zero t = zero\nu A (suc n) t = n\n"
    ));
    s
}

/// Elaboration steps of `s` and `u` at nesting depth `k`; both must be admitted.
fn steps(k: usize) -> (u64, u64) {
    let c = check_file(&program(k), antt_terms::StackBudget::UNLIMITED);
    assert!(c.stopped.is_none(), "k = {k}: {:?}", c.stopped);
    let get = |name: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert_eq!(
            d.status,
            Status::Admitted,
            "{name} at k = {k}: {:?}",
            d.errors
        );
        d.steps.elaboration
    };
    (get("s"), get("u"))
}

#[test]
fn what_an_entrys_type_mentions_costs_nothing_in_the_types_depth() {
    antt_terms::with_large_stack(|_| {
        let ks = [4usize, 8, 12];
        let counts: Vec<(u64, u64)> = ks.iter().map(|&k| steps(k)).collect();
        let report = ks
            .iter()
            .zip(&counts)
            .map(|(k, (s, u))| format!("k = {k}: s {s}, u {u}"))
            .collect::<Vec<_>>()
            .join("; ");
        println!("{report}");
        for (name, get) in [
            ("s", (|c: &(u64, u64)| c.0) as fn(&(u64, u64)) -> u64),
            ("u", |c: &(u64, u64)| c.1),
        ] {
            let (a, b, c) = (get(&counts[0]), get(&counts[1]), get(&counts[2]));
            // flat today (600 / 706 at every k); a tenth of slack for drift, none for growth
            assert!(
                b * 10 <= a * 11 && c * 10 <= a * 11,
                "`{name}`'s elaboration steps grow with the depth of an argument's type ({report}) — matches §6.5's mention test is paying for the type's size again"
            );
            assert!(
                c < 15_000,
                "`{name}` at k = 12 takes {c} elaboration steps ({report})"
            );
        }
    });
}
