// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt check` refuses a `mod _` block that has parameters and declares nothing, also when it
//! is not empty: an `open` and a fixity line declare nothing
//! (docs/elaborator/s4-bidirectional-rules.md, "`mod _ {ℓ̄} (Γ) where`"). The parameters here are
//! well typed. Empty and nested blocks, ill-typed parameters and the blocks that are accepted are
//! in antt-elab's test `a_module_block_with_parameters_that_declares_nothing_is_refused`.

mod common;

use std::path::PathBuf;
use std::process::Command;

/// `antt check`'s exit code, and what it prints, for ℕ, then `block`, then one more declaration.
fn checked(test: &str, block: &str) -> (Option<i32>, String) {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-cli-module-blocks-{test}-{}",
            std::process::id()
        ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{block}\nabbrev after : ℕ\nafter = zero\n"
    );
    common::write(dir.join("F.antt"), text).expect("a file");
    let out = Command::new(common::antt_program())
        .current_dir(&dir)
        .args(["check", "--no-cache", "F.antt"])
        .output()
        .expect("antt runs");
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
    (out.status.code(), said)
}

/// The block at `place` (line:column) is refused, and the file goes on: its `admitted` other
/// declarations are admitted.
fn refused_at(place: &str, admitted: usize, (code, said): (Option<i32>, String)) {
    assert_eq!(code, Some(1), "{said}");
    let refusal =
        format!("F.antt:{place}: Scope: this `mod _` block has parameters, but it holds no");
    assert!(said.contains(&refusal), "no `{refusal}` in: {said}");
    assert_eq!(
        (
            common::num_before(&said, " declaration(s) admitted"),
            common::num_before(&said, " rejected")
        ),
        (Some(admitted), Some(0)),
        "{said}"
    );
}

#[test]
fn a_block_that_only_opens_a_record_is_refused() {
    // (ℕ, `Box` and `after` are admitted)
    refused_at(
        "8:1",
        3,
        checked(
            "open",
            "record Box : Type 0 where\n  val : ℕ\n\nmod _ (b : Box) where\n  open b use val\n",
        ),
    );
}

#[test]
fn a_block_with_a_well_typed_parameter_and_only_a_fixity_line_is_refused() {
    refused_at(
        "5:1",
        2,
        checked("fixity", "mod _ (◌+◌ : ℕ → ℕ → ℕ) where\n  infixl 6 ◌+◌\n"),
    );
}
