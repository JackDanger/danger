# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_binary")
load("//tests:defs.bzl", "verdict_test")

rattle_binary(
    name = "rattle_format",
    proved = False,
    const_eval = True,
    logic = "//compiler:front_logic",
    deps = [
        "//compiler/base",
        "//compiler/lemmas/goals:goal_lemmas",
        "//library/std",
        "//tools/format",
    ],
)

rattle_binary(
    name = "rattle_format.proved",
    tags = ["manual"],
    const_eval = True,
    logic = "//compiler:front_logic",
    deps = [
        "//compiler/base",
        "//compiler/lemmas/goals:goal_lemmas",
        "//library/std",
        "//tools/format",
    ],
)

verdict_test(
    name = "rattle_format_verdict_test",
    tags = ["manual"],
    program = ":rattle_format.proved",
)
