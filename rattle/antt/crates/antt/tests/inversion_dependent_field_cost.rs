// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: inverting two derivations of an indexed relation through a constructor with a
//! DEPENDENT field (`ask : (s : S) → (T s → G S T) → G S T`) — matches §7.9 solves the index equations
//! through `Prim.tr`, and the case's body then applies a lemma with implicits, each of which
//! closes over the re-bound hypotheses and the goal. Without simplification
//! (clauses/lower/simp.rs; matches §7.2) those types
//! carry the unifier's residue — `R S T f (tr … refl k t) n`, projections out of the telescope's
//! record packing — and `inv` costs about a third more to elaborate and seven tenths more to
//! check. The counts are deterministic; the bounds are the measured figures with a fifth of
//! headroom, so a change that puts the residue back trips them and one that shifts a few
//! thousand steps does not. Re-measure and restate when the clause compiler's terms change on
//! purpose.

use std::path::Path;

#[test]
fn inversion_through_a_dependent_field_does_not_close_over_transport_residue() {
    antt_terms::with_large_stack(|stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures/surface/accept/clauses/InversionThroughDependentField.antt")
            .canonicalize()
            .expect("the fixture beside crates/");
        let src = std::fs::read_to_string(&path).expect("readable");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let inv = checked
            .decls
            .iter()
            .find(|d| d.name == "inv")
            .unwrap_or_else(|| panic!("no declaration inv: {:?}", checked.decls));
        assert_eq!(inv.status, antt_elab::session::Status::Admitted, "{inv:?}");
        // measured when set: 93,656 elaboration / 20,004 kernel steps (124,816 / 34,188 without the pass); the kernel's bound also holds
        // the clause check's own tasks
        assert!(
            inv.steps.elaboration <= 112_000,
            "`inv` took {} elaboration steps (bound 112,000; 93,656 when set): the re-bound entries' \
         types probably carry matches §7's transport residue again",
            inv.steps.elaboration
        );
        assert!(
            inv.steps.kernel <= 46_000,
            "`inv`'s kernel check, with the clause check's own task, took {} steps (bound 46,000; 38,165 when set): the body's implicit \
         arguments probably carry matches §7's transport residue again",
            inv.steps.kernel
        );
    });
}
