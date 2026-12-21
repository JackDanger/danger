// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Asks the linker for a build id in the `antt` executable on Linux: the cache tells builds apart
//! by it (`antt_elab::artifact::kernel_id`). Most C
//! compiler drivers ask for one by default; this makes it a property of the tree.
//!
//! Also refuses a release build under another workspace's profile.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let release = std::env::var("PROFILE").as_deref() == Ok("release");
    assert!(
        !release || std::path::Path::new("../../Cargo.toml").exists(),
        "antt's own Cargo.toml is not in use, so this build would lack overflow checks in the crates for large numbers. In antt's folder, put `tools/workspace/run` before the cargo command."
    );
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux") {
        println!("cargo:rustc-link-arg-bins=-Wl,--build-id=sha1");
    }
}
