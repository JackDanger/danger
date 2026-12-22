# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "apply",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:logic",
    threads = 4,
    deps = [
        "//compiler/backend/abi/layout",
        "//compiler/backend/codegen",
        "//compiler/backend/passes/optimize/rewrite",
        "//compiler/backend/passes/statics/executable:folded",
        "//compiler/base",
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/lemmas/std:std_lemmas",
        "//compiler/limits",
        "//compiler/mir",
        "//library/std",
    ],
)

theorem_test(
    name = "apply_test",
    tags = ["manual"],
    size = "small",
    crate = ":apply",
)
