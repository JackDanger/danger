// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a scrutinee, a motive and an argument of a recursive call that name a chain of `let`s, each used twice. The compiler of matches puts what the author wrote into its term as it was
//! elaborated, and writes the value of a `let` around the match as the `let`'s variable. Read back as a tree, each text doubles with each `let`.
//!
//! The text at twenty-four `let`s is made here from the fixture's, which has ten: a program that sweeps the fixtures may read a text as a tree.

use std::path::Path;

const IN_THE_FIXTURE: usize = 10;
const HERE: usize = 24;

/// The fixture's text with each chain of `let`s continued to [`HERE`].
fn longer(fixture: &str) -> String {
    let name = |k: usize| format!("a{k}");
    let (last, before) = (name(IN_THE_FIXTURE), name(IN_THE_FIXTURE - 1));
    let mut text = String::new();
    for line in fixture.lines() {
        if line.starts_with(&format!("  let {last} :")) {
            for k in IN_THE_FIXTURE..=HERE {
                let renamed = line.replace(&before, "BEFORE").replace(&last, &name(k));
                text.push_str(&renamed.replace("BEFORE", &name(k - 1)));
                text.push('\n');
            }
        } else {
            text.push_str(&line.replace(&last, &name(HERE)));
            text.push('\n');
        }
    }
    text
}

#[test]
fn a_chain_of_lets_is_not_written_out_by_the_compiler_of_matches() {
    antt_terms::with_large_stack(|stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures/surface/accept/clauses/WhatTheAuthorWroteKeepsItsLets.antt")
            .canonicalize()
            .expect("the fixture beside crates/");
        let src = longer(&std::fs::read_to_string(&path).expect("readable"));
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(checked.decls.len(), 14, "four data types and ten functions");
        for d in &checked.decls {
            assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
            let (name, elaboration, kernel) = (&d.name, d.steps.elaboration, d.steps.kernel);
            eprintln!("`{name}`: {elaboration} elaboration steps, {kernel} kernel steps");
            // (2²⁴ is some 16 million)
            assert!(
                elaboration <= 100_000 && kernel <= 100_000,
                "`{name}` took {elaboration} elaboration steps and {kernel} kernel steps (bound 100,000 for each): a chain of `let`s was probably written out as a tree"
            );
        }
    });
}
