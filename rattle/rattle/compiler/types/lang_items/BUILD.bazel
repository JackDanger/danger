# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "lang_items",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:front_logic",
    deps = [
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/types",
        "//library/std",
    ],
)

theorem_test(
    name = "lang_items_test",
    tags = ["manual"],
    size = "small",
    crate = ":lang_items",
)
