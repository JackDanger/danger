# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("@rules_rust//rust:defs.bzl", "rust_binary")
load("//tests:defs.bzl", "joined_test")

rust_binary(
    name = "image",
    srcs = ["main.rs"],
    edition = "2024",
    link_deps = ["//tests/ffi/library:exports"],
    tags = ["manual"],
)

joined_test(
    name = "host",
    crate = "//tests/ffi/library",
    image = ":image",
)
