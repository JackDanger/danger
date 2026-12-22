// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cases in `../../cases`.

use crate::{Build, read};
use base::ItemId;
use pool::Pool;

#[unconfined]
pub fn run_all(build: &mut Build, pool: &Pool, core: &str, cases: &str) {
    // These have no core, or a small one of their own.
    accept(build, pool, cases, &[("app", "traits")]);
    build.keep(0);
    accept(
        build,
        pool,
        cases,
        &[("core", "levels/library"), ("app", "levels/app")],
    );
    build.keep(0);
    accept(
        build,
        pool,
        cases,
        &[
            ("alloc", "types/library"),
            ("app", "types/app"),
            ("meaning", "types/meaning"),
        ],
    );
    refuse(
        build,
        pool,
        cases,
        "types/refused",
        &["DifferentParameters", "OtherInvariant"],
    );
    build.keep(0);
    accept(
        build,
        pool,
        cases,
        &[
            ("core", "futures/library"),
            ("app", "futures/app"),
            ("caller", "futures/caller"),
        ],
    );
    refuse(
        build,
        pool,
        cases,
        "futures/refused",
        &[
            "CanceledLinearFuture",
            "ClauseOnAsyncFunction",
            "UnknownClause",
        ],
    );
    build.keep(0);
    refuse(
        build,
        pool,
        cases,
        "lang_items",
        &[
            "needs_drop is not stated: IncompleteCore",
            "needs_poll is not stated: IncompleteCore",
            "NeedsCall-for-fn-u8 is not stated: IncompleteCore",
            "send is not stated: MethodOfMarker",
            "NeedsClone-for-u8 is not stated: Unsupported(BuiltInWitness)",
        ],
    );
    build.keep(0);

    accept(build, pool, core, &[("core", ".")]);
    refuse(
        build,
        pool,
        cases,
        "families",
        &[
            "impl-Holds-for-HoldsRefs is not stated: Unsupported(Family)",
            "impl-Holds-for-HoldsPlain is not stated: Unsupported(Family)",
            "impl-Holds-for-HoldsRefs has no description",
            "impl-Holds-for-HoldsPlain has no description",
        ],
    );
    build.keep(1);
    accept(build, pool, cases, &[("std", "boxes")]);
    accept(
        build,
        pool,
        cases,
        &[("code", "code"), ("meaning", "code/meaning")],
    );
    build.keep(2);
    accept(build, pool, cases, &[("app", "declarations")]);
    build.keep(2);
    accept(
        build,
        pool,
        cases,
        &[("app", "guarantees/app"), ("meaning", "guarantees/meaning")],
    );
    for name in ["total_with_rows", "calm_with_rows"] {
        assert!(
            build
                .summaries
                .find(ItemId::root("app").child(name))
                .is_some_and(|it| it.is_plain),
            "a mark is a claim"
        );
    }

    each_indent(build, pool, cases);
    each_section(build, pool, cases, "refused.rt", 2);
    each_section(build, pool, cases, "refused_guarantees.rt", 2);
    each_section(build, pool, cases, "refused_names.rt", 2);
    each_section(build, pool, cases, "refused_positions.rt", 2);
    each_section(build, pool, cases, "trait_specs.rt", 2);

    build.keep(1);
    accept(
        build,
        pool,
        cases,
        &[("alloc", "boxes"), ("std", "prelude")],
    );
    each_section(build, pool, cases, "refused_rings.rt", 3);
}

#[unconfined]
fn each_indent(build: &mut Build, pool: &Pool, cases: &str) {
    let text = read(&format!("{cases}/indents/app/src/lib.rt")).expect("the file is there");

    for line_start in ["\n", "\n  ", "\n           "] {
        build.keep(2);
        build.add_root(pool, "app", cases, text.replace("\n", line_start));
        assert!(has_outcome(build, "indents/app", "accepted"));
        assert!(
            build
                .summaries
                .find(ItemId::root("app").child("by_spec"))
                .is_some_and(|it| it.may_be_total),
            "a spec's triples are found"
        );

        accept(build, pool, cases, &[("meaning", "indents/meaning")]);
    }
}

#[unconfined]
fn accept(build: &mut Build, pool: &Pool, parent: &str, crates: &[(&str, &str)]) {
    for (name, folder) in crates {
        build.add_crate(pool, name, &format!("{parent}/{folder}"));
        assert!(has_outcome(build, folder, "accepted"));
    }
}

/// A section that starts so says why its item has a description all the same, or needs none.
const DESCRIBED: &str = "// Described: ";

/// The crate depends on just the first one.
#[unconfined]
fn refuse(build: &mut Build, pool: &Pool, parent: &str, folder: &str, errors: &[&str]) {
    build.keep(1);
    build.add_crate(pool, "refused", &format!("{parent}/{folder}"));

    for expected in errors {
        assert!(has_outcome(build, folder, expected));
    }
}

/// Each depends on the first `below` crates.
#[unconfined]
fn each_section(build: &mut Build, pool: &Pool, cases: &str, file: &str, below: usize) {
    let text = read(&format!("{cases}/{file}")).expect("the file is there");
    let mut outcomes = Vec::new();

    for section in text.split("\n// ---- ").skip(1) {
        let (heading, source) = section.split_once("\n").expect("a section has a heading");
        let (title, expected) = heading
            .rsplit_once(": ")
            .expect("a heading ends with an outcome");

        // Summaries outlast their crate, so each section needs ids of its own.
        let name = format!("{}_{}", file.replace(".rt", ""), outcomes.len());
        let renamed = source.replace("Rattle.app.", format!("Rattle.{name}.").as_str());
        build.keep(below);
        build.add_root(pool, &name, cases, renamed);
        outcomes.push(has_outcome(build, title, expected));

        // `statements` isn't trusted to refuse it.
        if build
            .errors
            .iter()
            .any(|error| error.contains("is not stated"))
            && !source.starts_with(DESCRIBED)
            && expected != "OpaqueInTrait"
            // This refusal is in `data/rules/impls.rt`, which is trusted.
            && expected != "PinnedButUnpin"
            // No theorem rests on these refusals.
            && expected != "MixedTriples"
            && expected != "NeedsModel"
            && expected != "OverriddenUnderDefault"
            && !expected.starts_with("DeriveO")
        {
            outcomes.push(has_outcome(build, title, "has no description"));
        }
    }

    assert!(!outcomes.is_empty() && !outcomes.contains(&false));
    println!("every case passes, with {} outcomes", outcomes.len());
}

/// Prints the errors if it doesn't.
#[unconfined]
fn has_outcome(build: &Build, title: &str, expected: &str) -> bool {
    let has_it = if expected == "accepted" {
        build.errors.is_empty()
    } else {
        build.errors.iter().any(|error| error.contains(expected))
            && !build.errors.iter().any(|error| error.contains("IllFormed"))
    };

    if !has_it {
        println!("{title}: expected {expected}");
        for error in &build.errors {
            println!("  {error}");
        }
    }
    has_it
}
