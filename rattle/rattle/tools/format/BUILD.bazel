# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "format",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:front_logic",
    threads = 8,
    deps = [
        "//compiler/base",
        "//compiler/base/walk",
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/syntax",
        "//library/std",
    ],
)

theorem_test(
    name = "format_test",
    tags = ["manual"],
    size = "small",
    crate = ":format",
)
