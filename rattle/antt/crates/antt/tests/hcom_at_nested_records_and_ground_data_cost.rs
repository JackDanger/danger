// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guards for `hcom`: at a record nested in its own first field, and round a closed unary number.

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Pair (A B : Type 0) : Type 0 where
  fst : A
  snd : B

abbrev Nest : ℕ → Type 0
Nest zero = ℕ
Nest (suc n) = Pair (Nest n) ℕ

abbrev nest : (n : ℕ) → Nest n
nest zero = zero
nest (suc n) = record { fst = nest n; snd = zero }

abbrev first : (n : ℕ) → Nest n → ℕ
first zero x = x
first (suc n) x = first n x.fst

abbrev wrapped : ℕ → ℕ
wrapped zero = zero
wrapped (suc n) = hcom 0 1 (suc (wrapped n)) [ ]

";

/// The kernel's steps for `t`, whose text has the unary number `n` for each `#`.
fn steps(t: &'static str, n: usize) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let number = format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n));
        let checked =
            antt_elab::session::check_file(&format!("{PRELUDE}{}", t.replace('#', &number)), stack);
        let d = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        d.steps.kernel
    })
}

/// Twice the levels may not cost four times as much. (With fillers computed at once, each level doubles the cost.)
#[test]
fn at_a_record_nested_in_its_first_field() {
    let t =
        "t : (a : 𝕀) → Id ℕ (first # (hcom 0 1 (nest #) [ a = 0 ↦ _. nest # ])) zero\nt a = refl\n";
    let (small, large) = (steps(t, 8), steps(t, 16));
    assert!(large < 4 * small, "{small} at 8 levels, {large} at 16");
}

/// Twice the layers may not cost three times as much. (If each composite walks the layers beneath it, they cost four times.)
#[test]
fn round_each_layer_of_a_closed_number() {
    let t = "t : Id ℕ (wrapped #) #\nt = refl\n";
    let (small, large) = (steps(t, 200), steps(t, 400));
    assert!(large < 3 * small, "{small} at 200 layers, {large} at 400");
}
