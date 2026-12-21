# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library", "rattle_test")

rattle_library(
    name = "halves",
    deps = ["//library/std"],
)

rattle_test(
    name = "halves_test",
    size = "small",
    crate = ":halves",
)
