# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_binary")

rattle_binary(
    name = "random_program",
    proved = False,
    const_eval = True,
    logic = "//compiler:front_logic",
    deps = [
        "//compiler/lemmas/goals:goal_lemmas",
        "//library/access",
        "//library/std",
    ],
)

rattle_binary(
    name = "random_program.proved",
    tags = ["manual"],
    const_eval = True,
    logic = "//compiler:front_logic",
    deps = [
        "//compiler/lemmas/goals:goal_lemmas",
        "//library/access",
        "//library/std",
    ],
)
