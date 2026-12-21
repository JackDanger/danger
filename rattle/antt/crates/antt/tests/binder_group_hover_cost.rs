// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: recording hover information (`antt info`, the editor) for a declaration with a
//! WIDE binder group `(x₁ … xₙ : A)`. The shared type `A` is elaborated once per binder (for a
//! repeat, under the first binder's surface numbering); each of those
//! elaborations once also recorded `A`'s nodes for hover again, and every such record moved the
//! live display scope's mask over the group off and back on — a pass over the group per binder,
//! quadratic in its width (release: 4,000 binders 3.9 s, 8,000 binders 14.9 s, `antt check`
//! 0.09 s). Now a repeat's elaboration records nothing: `A`'s nodes are
//! recorded once, from the first binder, and the time is linear (8,000 binders 0.17 s). The
//! guard counts records rather than seconds: a fixed number per node of `A` (as many as a
//! three-binder group's), however wide the group.

#[test]
fn a_binder_groups_shared_type_is_recorded_once_not_once_per_binder() {
    antt_terms::with_large_stack(|stack| {
        let (wide_ty, wide_all) = records_for(stack, 1500);
        let (narrow_ty, _) = records_for(stack, 3);
        assert_eq!(
            wide_ty, narrow_ty,
            "the shared type of a 1,500-binder group was recorded {wide_ty} times for hover, a \
             3-binder group's {narrow_ty} times (once per binder again?): elab/mod.rs \
             `Elab::ty_of_group`"
        );
        // and the whole file's records stay proportional to its size, not to N²
        assert!(
            wide_all < 8 * 1500,
            "{wide_all} hover records for a 1,500-binder group"
        );
    });
}

/// (hover records at the group's shared type, hover records in all) for an `n`-binder group.
fn records_for(stack: antt_terms::StackBudget, n: usize) -> (usize, usize) {
    {
        let names: Vec<String> = (0..n).map(|i| format!("v{}", word(i))).collect();
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev f : ({} : ℕ) → ℕ\nf {} = zero\n",
            names.join(" "),
            names.join(" ")
        );
        let opts = antt_elab::session::CheckOptions {
            record_info: true,
            ..antt_elab::session::CheckOptions::on(stack)
        };
        let checked = antt_elab::session::check_file_with(&src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(
            checked
                .decls
                .iter()
                .all(|d| d.status == antt_elab::session::Status::Admitted),
            "{:?}",
            checked.decls
        );
        // the shared type's `ℕ`: the byte span of its one occurrence in the group
        let at = src.find(" : ℕ) → ℕ").expect("the group's type") + " : ".len();
        let records = checked
            .info
            .iter()
            .filter(|i| i.span.start as usize == at)
            .count();
        (records, checked.info.len())
    }
}

/// `i` in letters (`aaa`, `aab`, …): names that are not one another's suffixed forms.
fn word(i: usize) -> String {
    let mut s = String::new();
    let mut k = i;
    for _ in 0..3 {
        s.insert(0, (b'a' + (k % 26) as u8) as char);
        k /= 26;
    }
    s
}
