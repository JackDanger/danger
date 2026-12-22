# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "folded",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:logic",
    threads = 8,
    deps = [
        "//compiler/backend/build/beside",
        "//compiler/backend/codegen",
        "//compiler/backend/link",
        "//compiler/backend/object",
        "//compiler/backend/passes/recursion/executable:recurred",
        "//compiler/backend/refinement/linux",
        "//compiler/mir",
        "//library/std",
    ],
)

theorem_test(
    name = "folded_test",
    tags = ["manual"],
    size = "small",
    crate = ":folded",
)
