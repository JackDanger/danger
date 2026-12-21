// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: matches §13's check on a clause body of nested shared `let`s. A value keeps a `let`'s sharing and its read-back
//! does not: the fixture's twenty-two nested `let`s of pairs, each used four times, read back exponentially
//! (past 10 M steps). The check compares the two
//! sides as VALUES, the kernel's record of decided judgments keeping the comparison to the distinct pairs.
//! The count is deterministic; the bound leaves room for the comparison to change but not for a
//! read-back of the body, nor for the record to stop listening early in the task.

use std::path::Path;

#[test]
fn nested_shared_lets_are_checked_without_an_exponential_readback() {
    antt_terms::with_large_stack(|stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures/surface/accept/clauses/NestedSharedLets.antt")
            .canonicalize()
            .expect("the fixture beside crates/");
        let src = std::fs::read_to_string(&path).expect("readable");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = checked
            .decls
            .iter()
            .find(|d| d.name == "f")
            .unwrap_or_else(|| panic!("no declaration f: {:?}", checked.decls));
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        let steps = d.steps.elaboration;
        eprintln!("`f`: {steps} elaboration steps");
        // measured: 4,072 (the body is elaborated twice)
        assert!(
            steps <= 20_000,
            "`f` took {steps} elaboration steps (bound 20,000; 4,072 when set): matches §13's check is probably reading the \
             nested-`let` body back instead of comparing the shared values (matches_sem/oracle.rs `state`)"
        );
    });
}
