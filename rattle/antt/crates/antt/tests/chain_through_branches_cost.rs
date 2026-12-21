// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard:
//! `depth` nested dimension binders leave a chain of thunks, one branch each, that `Store::hop` never shortens. If every
//! field walked it, that would cost 2^`doublings` × 16 × (`depth` − 2) units of toil: the lookup of the variable passes the first
//! thunk, and the last hop, to `zero`, is not metered. The toil limit allows 32 units for each step of the step limit.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::StackBudget;
use antt_terms::store::Limits;

/// `end`: what the chain ends at, a term over the variable `x`.
fn climbing(depth: usize, doublings: usize, end: &str) -> String {
    let mut s = String::from(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata T : Type 0 where\n  leaf : T\n  node : ",
    );
    s += &"ℕ → ".repeat(16);
    s += "T → T\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
          abbrev dbl : ℕ → ℕ\ndbl = elim [ zero ↦ zero | suc (m → h) ↦ suc (suc h) ]\n\nabbrev depth : T → ℕ\n\
          depth = elim [ leaf ↦ zero | node ";
    s += &"_ ".repeat(16);
    s += "(t → h) ↦ suc h ]\n\nabbrev big : ℕ\nbig = ";
    s += &"dbl (".repeat(doublings);
    s += "suc zero";
    s += &")".repeat(doublings);
    s += "\n\nprobe : (x : ℕ) (";
    for k in 1..=depth {
        s += &format!("i{k} ");
    }
    s += &format!(": 𝕀) → ℕ\nprobe = λ x i1. let y1 : ℕ = {end} in\n");
    for k in 2..=depth {
        s += &format!("  λ i{k}. let y{k} : ℕ = y{} in\n", k - 1);
    }
    s += &format!("  let f0 : Path ℕ y{depth} ({end}) = λ _. {end} in\n");
    s += "  let t : T = elim big as (λ _. T) [ zero ↦ leaf | suc (m → h) ↦ node ";
    s += &format!("y{depth} ").repeat(16);
    s += "h ] in\n  let f1 : Path ℕ (depth t) big = λ _. depth t in\n  zero\n";
    s
}

/// 2^10 values over a chain of 100 thunks would cost 1,605,632 units if each field walked the chain. A step limit of 40,000 allows
/// 1,280,000. A chain that ends at an open value is never shortened: there the first field alone walks it.
#[test]
fn values_built_over_a_chain_through_many_branches_do_not_walk_it_each_time() {
    admitted("zero");
    admitted("suc x");
}

fn admitted(end: &'static str) {
    antt_terms::with_large_stack(move |stack| {
        let limits = Limits {
            stack,
            ..Limits::on(StackBudget::UNLIMITED).with_max_steps(40_000)
        };
        let checked = check_file_with(&climbing(100, 10, end), CheckOptions::under(limits));
        let d = (checked.decls.iter().find(|d| d.name == "probe"))
            .unwrap_or_else(|| panic!("`probe` is not in the report: {:?}", checked.stopped));
        assert_eq!(
            d.status,
            Status::Admitted,
            "steps {:?}: {:?}",
            d.steps,
            d.errors
        );
    });
}
