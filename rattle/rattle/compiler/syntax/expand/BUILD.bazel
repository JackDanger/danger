# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "expansion",
    proves_on_build = False,
    const_eval = True,
    large = True,
    logic = "//compiler:front_logic",
    threads = 8,
    deps = [
        "//compiler/base",
        "//compiler/encoding",
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/limits",
        "//compiler/syntax",
        "//library/std",
    ],
)

theorem_test(
    name = "expansion_test",
    tags = ["manual"],
    size = "small",
    crate = ":expansion",
)
