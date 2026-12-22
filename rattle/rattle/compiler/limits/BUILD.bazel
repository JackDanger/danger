# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "limits",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:front_logic",
    deps = [
        "//compiler/lemmas/goals:goal_lemmas",
        "//library/std",
    ],
)

theorem_test(
    name = "limits_test",
    tags = ["manual"],
    size = "small",
    crate = ":limits",
)
