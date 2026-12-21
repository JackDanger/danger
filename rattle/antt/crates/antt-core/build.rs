// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses a release build under another workspace's profile.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let release = std::env::var("PROFILE").as_deref() == Ok("release");
    assert!(
        !release || std::path::Path::new("../../Cargo.toml").exists(),
        "antt's own Cargo.toml is not in use, so this build would lack overflow checks in the crates for large numbers. In antt's folder, put `tools/workspace/run` before the cargo command."
    );
}
