# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "assembled",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:logic",
    deps = [
        "//compiler/backend/build/beside",
        "//compiler/backend/codegen",
        "//compiler/backend/codegen/baseline/refinement:x64_refinement",
        "//compiler/backend/codegen/common/assembly:x64_assembly",
        "//compiler/backend/codegen/common/linking:x64_linking",
        "//compiler/backend/link",
        "//compiler/backend/object",
        "//compiler/backend/refinement/linux",
        "//compiler/lemmas/goals:goal_lemmas",
        "//library/std",
    ],
)

theorem_test(
    name = "assembled_test",
    tags = ["manual"],
    size = "small",
    crate = ":assembled",
)
