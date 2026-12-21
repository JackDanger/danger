// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Case splits that wait on a folded call do not copy its long spine.

use antt_elab::session::{Status, check_file};

/// The kernel's peak memory while it checks that 2 ^ `k` reads and writes of a tree end in `ends`; `None` if that is refused. Each split waits on a call (`flip k`).
fn peak(k: usize, ends: &str) -> Option<u64> {
    let text = format!(
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  no yes : B

data T : Type 0 where
  leaf : B → T
  node : T → T → T

abbrev flip : B → B
flip no = yes
flip yes = no

abbrev get : T → B → B
get (leaf a) k = a
get (node l r) k = elim (flip k) [ no ↦ get l k | yes ↦ get r k ]

abbrev set : T → B → B → T
set (leaf a) k v = leaf v
set (node l r) k v = elim (flip k) [ no ↦ node (set l k v) r | yes ↦ node l (set r k v) ]

abbrev run : ℕ → T → B
run zero t = yes
run (suc n) t = elim (get t yes) [ no ↦ run n (set t yes yes) | yes ↦ run n (set t yes no) ]

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

t : Id B (run ({}1{}) (node (node (leaf no) (leaf no)) (leaf no))) {ends}
t = refl
",
        "dbl (".repeat(k),
        ")".repeat(k)
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        let t = checked.decls.last().expect("t");
        (t.status == Status::Admitted).then_some(t.memory.kernel_peak_bytes)
    })
}

/// Measured: 7.9 and 15.8 MB; once 157 and 616.
#[test]
fn memory_grows_as_the_run_does() {
    let [short, long] = [11, 12].map(|k| peak(k, "yes").expect("admitted"));
    assert!(
        long < 3 * short && long < 30_000_000,
        "peak bytes at 2^11 and 2^12 steps: {short}, {long}"
    );
    assert_eq!(peak(8, "no"), None);
}
