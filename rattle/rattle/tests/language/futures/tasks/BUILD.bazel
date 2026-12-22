# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "imports_test")

rattle_library(
    name = "tasks",
    # It follows raw pointers, and has no proofs.
    proved = False,
)

imports_test(
    name = "no_allocator_test",
    crate = ":tasks",
    has = "core::mem::swap",
    lacks = "allocate",
)
