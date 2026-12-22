// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A numeral makes a term 65,536 constructors deep from five characters, so no probed descent
//! has gone down that far before the elaborator's own walks over the finished term meet it
//! (`crates/antt-terms/src/stack.rs`; docs/elaborator/s4 §4.5 "numerals"). On a stack too small
//! for a frame per constructor, each program here must end in an answer, the item's `ResourceLimit`
//! refusal, and not in "has overflowed its stack", which aborts the test process.

use antt_elab::session::{CheckOptions, check_file_with};

const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n";

/// The kind of `name`'s first error when `NAT` and `decls` are checked on a 4 MiB thread.
fn first_error_on_a_small_stack(decls: &str, name: &'static str) -> Option<String> {
    let src = format!("{NAT}{decls}");
    let bytes = 4 << 20;
    std::thread::Builder::new()
        .stack_size(bytes)
        .spawn(move || {
            let stack = antt_terms::StackBudget::at_thread_entry(bytes);
            let checked = check_file_with(&src, CheckOptions::on(stack));
            assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
            let d = (checked.decls.iter().find(|d| d.name == name)).expect("the declaration");
            d.errors.first().map(|e| e.kind.name())
        })
        .expect("a thread")
        .join()
        .expect("the check answers")
}

/// Synthesizing a section shifts the application so far (`termmap`), before anything probed has
/// walked the numeral.
#[test]
fn a_term_pass_over_a_numeral_probes_the_stack() {
    let kind =
        first_error_on_a_small_stack("abbrev t : ℕ\nt = let g = (65536 +◌) in g zero\n", "t");
    assert_eq!(kind.as_deref(), Some("ResourceLimit"));
}

/// A recursive call's argument and a `where` function's body are scanned for what they mention by a
/// recursion that holds no store and so cannot probe (`Scan::go`): it walks the chain in a loop.
#[test]
fn the_unifiers_scan_takes_no_stack_for_a_numeral() {
    for (decls, name) in [
        (
            "abbrev f : ℕ → ℕ → ℕ\nf zero k = k\nf (suc n) k = f n 65536\n",
            "f",
        ),
        (
            "abbrev g : ℕ → ℕ\ng n = go n\n  where\n    go : ℕ → ℕ\n    go m = 65536\n",
            "g",
        ),
    ] {
        let kind = first_error_on_a_small_stack(decls, name);
        assert_eq!(kind.as_deref(), Some("ResourceLimit"), "{name}");
    }
}
