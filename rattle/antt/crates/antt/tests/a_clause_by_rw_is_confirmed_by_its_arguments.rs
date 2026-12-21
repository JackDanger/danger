// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The question whether a clause holds costs little where its right side is an `rw` or a `simp`.

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Side : Type 0 where
  left right : Side

f : ℕ → ℕ
f n = n

record R0 (a : ℕ) : Type 0 where
  same : Path ℕ (f a) (f a)

";

/// The kernel's steps for clauses that rewrite in a nest of records and functions of the given depth, two of them after a step by `↔`.
fn steps(depth: usize) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let level = |k: usize| {
            let below = k - 1;
            format!(
                "record R{k} (a : ℕ) : Type 0 where\n  one : (n : ℕ) → Path ℕ (f n) a → R{below} a\n  other : (n : ℕ) → Path ℕ a (f n) → R{below} a\n\n"
            )
        };
        let nest: String = (1..=depth).map(level).collect();
        let text = format!(
            "{HEAD}{nest}t : (a b : ℕ) → Path ℕ a b → R{depth} b → Side → R{depth} a\nt a b e h left = rw e h\nt a b e h right = simp e h\n
mod _ (W : ℕ → Type 0) (g : ℕ → ℕ) (is : (x : ℕ) → (W x → R{depth} (g x)) × (R{depth} (g x) → W x)) (a b : ℕ) (e : Path ℕ (g a) b) (h : R{depth} b) where
  u : Side → W a\n  u left = simp (is, e) h\n  u right = simp (is, e) h\n"
        );
        let checked = antt_elab::session::check_file(&text, stack);
        let of = |name| {
            let t = checked.decls.iter().find(|d| d.name == name).expect(name);
            assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
            t.steps.kernel
        };
        of("t") + of("u")
    })
}

/// Compared leaf by leaf, each level doubles the cost.
#[test]
fn a_deeper_goal_costs_no_more() {
    let (small, large) = (steps(2), steps(8));
    assert!(large < 2 * small, "{small} at depth 2, {large} at depth 8");
}
