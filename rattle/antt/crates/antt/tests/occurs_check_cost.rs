// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: matches §7.9's occurs check on a solved index reads it back FOLDED first and unfolds
//! only to confirm an occurrence the folded form reports (clauses/lower/unify.rs `occurs`;
//! matches §7.9, the solution step's as-built note). `hdHeavy` matches `rcons` at indices
//! that compute to `ucons (heavy x) …`, where `heavy x`'s normal form is a tree of 2¹² leaves in
//! each of sixteen branches: read back fully unfolded, its
//! four solutions cost 4.8 M elaboration steps (linear in that normal form); folded, `hdHeavy`
//! costs what `hdLight` — the same program over a constant index function — does. The counts
//! are deterministic; the bounds are the measured figures with about a fifth of headroom, so a
//! change that reads solutions back unfolded again trips `hdHeavy`'s and one that shifts a few
//! thousand steps does not. Re-measure and restate when the clause compiler's terms change on
//! purpose.

use std::path::Path;

#[test]
fn the_occurs_check_reads_a_solved_index_back_unfolded_only_to_confirm_an_occurrence() {
    antt_terms::with_large_stack(|stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures/surface/accept/clauses/OccursCheckFoldedFirst.antt")
            .canonicalize()
            .expect("the fixture beside crates/");
        let src = std::fs::read_to_string(&path).expect("readable");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let steps = |name: &str| {
            let d = checked
                .decls
                .iter()
                .find(|d| d.name == name)
                .unwrap_or_else(|| panic!("no declaration {name}: {:?}", checked.decls));
            assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
            d.steps.elaboration
        };
        // measured when set: hdLight 82,563, hdHeavy 87,100 (4,806,910 reading back unfolded)
        let (light, heavy) = (steps("hdLight"), steps("hdHeavy"));
        assert!(
            heavy <= 105_000,
            "`hdHeavy` took {heavy} elaboration steps (bound 105,000; 87,100 when set; `hdLight` takes \
             {light}): matches §7.9's occurs check is probably reading the solved index back fully unfolded \
             again (matches §7.9's solution step)"
        );
        assert!(
            light <= 100_000,
            "`hdLight` took {light} elaboration steps (bound 100,000; 82,563 when set)"
        );
    });
}
