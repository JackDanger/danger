// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `elim` expression that is not flat has its cases checked, each closed over what it names of the context (docs/elaborator/matches, 13.11). It does not pay for the rest.

use antt_elab::session::{Status, check_file};

/// The steps, the kernel's among them, of `elims` such expressions, written after `lets` other `let`s.
fn steps(elims: usize, lets: usize) -> u64 {
    let mut text =
        String::from("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nt : ℕ → ℕ\nt x =\n");
    for k in 0..lets {
        text += &format!("  let a{k} : ℕ = x in\n");
    }
    for k in 0..elims {
        text += &format!(
            "  let e{k} : ℕ = elim x [ zero ↦ zero | suc zero ↦ zero | suc (suc m) ↦ m ] in\n"
        );
    }
    text += "  x\n";
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        t.steps.elaboration + t.steps.kernel
    })
}

#[test]
fn the_check_of_an_elim_stops_at_the_entries_that_it_keeps() {
    let more = |lets| steps(64, lets) - steps(0, lets);
    let (few, many) = (more(64), more(4096));
    assert!(
        many <= 2 * few,
        "{few} steps after 64 lets, {many} after 4,096"
    );
}
