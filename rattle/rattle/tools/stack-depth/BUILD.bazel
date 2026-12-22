# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_binary")
load("//tests:defs.bzl", "verdict_test")

rattle_binary(
    name = "stack_depth",
    proved = False,
    const_eval = True,
    logic = "//compiler:backend_logic",
    deps = [
        "//compiler/backend/abi/layout",
        "//compiler/backend/bodies:mir_library",
        "//compiler/backend/codegen",
        "//compiler/backend/object",
        "//compiler/base",
        "//compiler/cli/header:file_header",
        "//compiler/encoding",
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/limits",
        "//compiler/mir",
        "//compiler/pool",
        "//library/std",
    ],
)

rattle_binary(
    name = "stack_depth.proved",
    tags = ["manual"],
    const_eval = True,
    logic = "//compiler:backend_logic",
    deps = [
        "//compiler/backend/abi/layout",
        "//compiler/backend/bodies:mir_library",
        "//compiler/backend/codegen",
        "//compiler/backend/object",
        "//compiler/base",
        "//compiler/cli/header:file_header",
        "//compiler/encoding",
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/limits",
        "//compiler/mir",
        "//compiler/pool",
        "//library/std",
    ],
)

verdict_test(
    name = "stack_depth_verdict_test",
    tags = ["manual"],
    program = ":stack_depth.proved",
)
