# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("@rules_rust//rust:defs.bzl", "rust_test")
load("//bazel:rust.bzl", "RUSTC_FLAGS")

rust_test(
    name = "memory_test",
    size = "small",
    srcs = [
        "memory.rs",
        "memory/tests.rs",
    ],
    crate_root = "memory.rs",
    edition = "2024",
    rustc_flags = RUSTC_FLAGS,
)

rust_test(
    name = "allocator_test",
    size = "small",
    srcs = [
        "allocator.rs",
        "allocator/tests.rs",
    ],
    crate_root = "allocator.rs",
    edition = "2024",
    rustc_flags = RUSTC_FLAGS,
)
