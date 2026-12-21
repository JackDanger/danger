# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "trace",
)

theorem_test(
    name = "trace_test",
    size = "small",
    crate = ":trace",
)
