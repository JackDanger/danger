// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursion over shared data costs its nodes, not its paths, in an indexed family too.

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bit : Type 0 where
  off on : Bit

data Tree : ℕ → Type 0 where
  leaf : Bit → Tree zero
  node : {n : ℕ} → Tree n → Tree n → Tree (suc n)

abbrev both : Bit → Bit → Bit
both off b = off
both on b = b

abbrev all : {n : ℕ} → Tree n → Bit
all (leaf b) = b
all (node l r) = both (all l) (all r)

abbrev other : {n : ℕ} → Tree n → Bit
other (leaf b) = off
other (node l r) = both (other l) (other r)

abbrev full : (n : ℕ) → Tree n
full zero = leaf on
full (suc n) = let t : Tree n = full n in node t t

";

/// The verdict on `claim`, with the unary number `depth` for `#`, and the kernel's steps.
fn checked(claim: &'static str, depth: usize) -> (antt_elab::session::Status, u64) {
    antt_terms::with_large_stack(move |stack| {
        let number = format!("{}zero{}", "(suc ".repeat(depth), ")".repeat(depth));
        let text = format!("{HEAD}t : {}\nt = refl\n", claim.replace('#', &number));
        let checked = antt_elab::session::check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        (t.status, t.steps.kernel)
    })
}

#[test]
fn twice_the_depth_costs_about_twice_as_much() {
    let (small, large) = (
        checked("Id Bit (all (full #)) on", 8),
        checked("Id Bit (all (full #)) on", 16),
    );
    assert_eq!(large.0, antt_elab::session::Status::Admitted);
    assert!(large.1 < 4 * small.1, "{small:?} at 8, {large:?} at 16");
}

/// Two functions walk the same nodes, and neither takes the other's answers.
#[test]
fn another_eliminator_has_its_own_answers() {
    let claim = "let t : Tree # = full # in Id Bit (both (all t) (both (all t) (other t))) on";
    assert_eq!(checked(claim, 4).0, antt_elab::session::Status::Rejected);
}
