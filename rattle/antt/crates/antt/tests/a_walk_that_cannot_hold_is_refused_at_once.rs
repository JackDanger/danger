// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two calls whose arguments were found apart are unfolded where they stand, also when the walk along them outruns what one step decides
//! in place. Each `clause` takes a row whose `tag` it does not read, after seventy other arguments.
//! The false statements are core fixtures (`fixtures/reject/core`, `…TakenBackWalk…`): the elaborator would refuse them before the kernel.

use antt_elab::session::{Status, check_file};

/// The status and the kernel's steps of `H (spec r …) → H (spec r' …)`, where `r` and `r'` differ in `tag` and `spec` has `n` clauses.
fn checked(n: usize) -> (Status, u64) {
    let lead = 70;
    let names: String = (0..lead).map(|k| format!("u{k} ")).collect();
    let (types, given) = ("ℕ → ".repeat(lead), "v ".repeat(lead));
    let clauses: String = (0..n)
        .map(|k| {
            let number = format!("{}zero{}", "(suc ".repeat(k), ")".repeat(k));
            format!("both (clause Q {given}r {number}) (")
        })
        .collect();
    let close = ")".repeat(n);
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Row : Type 0 where
  a : ℕ
  b : ℕ
  tag : ℕ

abbrev row : ℕ → ℕ → Row
row t v = record {{ a = v; b = v; tag = t }}

abbrev norm : Row → Row
norm r = record {{ a = r.a; b = r.b; tag = r.tag }}

abbrev both : (ℕ → Type 0) → (ℕ → Type 0) → ℕ → Type 0
both P R m = (x : ℕ) → P x → R x → R (suc m)

abbrev clause : (ℕ → ℕ → Type 0) → {types}Row → ℕ → ℕ → Type 0
clause Q {names}r k m = Q r.a k × Q r.b m

abbrev spec : Row → (ℕ → ℕ → Type 0) → ℕ → ℕ → ℕ → Type 0
spec r Q v e = {clauses}Q e{close}

t : (Q : ℕ → ℕ → Type 0) (v : ℕ) (H : (ℕ → Type 0) → Type 0)
  → H (spec (norm (row zero v)) Q v v) → H (spec (norm (row (suc zero) v)) Q v v)
t Q v H h = h
"
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        (t.status, t.steps.kernel)
    })
}

/// A walk that failed late would unfold `both`, which names the rest of the chain twice: the cost would double with each clause.
#[test]
fn twice_the_clauses_cost_twice_the_steps() {
    let (short, long) = (checked(12), checked(24));
    assert_eq!((short.0, long.0), (Status::Admitted, Status::Admitted));
    assert!(long.1 < 3 * short.1, "{short:?} at 12, {long:?} at 24");
}
