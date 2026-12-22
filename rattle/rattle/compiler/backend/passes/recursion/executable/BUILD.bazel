# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "recurred",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:logic",
    threads = 8,
    deps = [
        "//compiler/backend/codegen",
        "//compiler/backend/link",
        "//compiler/backend/passes/common/executable:inlined",
        "//compiler/backend/passes/recursion/outcome:recursion_outcome",
        "//compiler/backend/refinement/linux",
        "//compiler/mir",
        "//library/std",
    ],
)

theorem_test(
    name = "recurred_test",
    tags = ["manual"],
    size = "small",
    crate = ":recurred",
)
