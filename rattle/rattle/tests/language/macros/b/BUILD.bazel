# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")

rattle_library(
    name = "b",
    # It owes goals, and has no proofs.
    proved = False,
    deps = [
        "//library/std",
        "//tests/language/macros/a",
    ],
)
