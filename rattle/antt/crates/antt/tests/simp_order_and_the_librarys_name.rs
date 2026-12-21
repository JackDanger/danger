// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `simp` applies a law that permutes its variables only where that makes the term smaller in an order of its own, which tells
//! two definitions of one size apart by name (docs/elaborator/s4-bidirectional-rules.md §4.13). A kernel name begins with its
//! library's name, which the project file gives. What `simp` does must not turn on that name.

mod common;

use std::path::PathBuf;
use std::process::Command;

const BASE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

pub c : ℕ → ℕ
c n = n
";

/// The status with which `antt check` ends on a text of the library `t` that sorts `p a + c a`, where `p` is its own and `c` is of
/// another library, named `other`.
fn checked(other: &str) -> Option<i32> {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-test-simp-order-{other}-{}",
            std::process::id()
        ));
    let _ = std::fs::remove_dir_all(&dir);
    for sub in ["src", "dep"] {
        std::fs::create_dir_all(dir.join(sub)).expect("a directory of the test's own");
    }
    let project = format!(r#"{{"name":"t","mounts":{{"{other}":"dep"}}}}"#);
    common::lay_project(&dir, &project);
    common::write(dir.join("dep/Base.antt"), BASE).expect("a file");
    let user = format!(
        "from {other}.Base use ℕ, ◌+◌, ◌≡◌, c\n\np : ℕ → ℕ\np n = n\n\nsorted : (comm : (x y : ℕ) → x + y ≡ y + x) (Q : ℕ → Type 0) (a : ℕ) → Q (c a + p a) → Q (p a + c a)\nsorted comm Q a h = simp comm h\n"
    );
    common::write(dir.join("src/User.antt"), user).expect("a file");
    let out = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", dir.join("cache"))
        .current_dir(&dir)
        .args(["check", "src/User.antt"])
        .output()
        .expect("antt runs");
    out.status.code()
}

/// `Base.c` comes before `User.p`, whatever the two libraries are called: `aaa` sorts before `t`, and `zzz` after it.
#[test]
fn a_library_renamed_leaves_what_simp_sorts_as_it_was() {
    assert_eq!(checked("aaa"), Some(0));
    assert_eq!(checked("zzz"), Some(0));
}
