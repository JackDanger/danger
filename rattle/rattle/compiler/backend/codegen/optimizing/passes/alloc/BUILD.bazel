# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "register_alloc",
    proves_on_build = False,
    const_eval = True,
    large = True,
    logic = "//compiler:front_logic",
    threads = 6,
    deps = [
        "//compiler/backend/codegen/optimizing/ir/ids",
        "//compiler/backend/codegen/optimizing/ir/low:wide_low",
        "//compiler/backend/codegen/optimizing/ir/low_func",
        "//compiler/backend/codegen/optimizing/ir/refusal",
        "//compiler/backend/codegen/optimizing/support",
        "//compiler/backend/x86/machine",
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/limits/optimizing:wide_limits",
        "//library/std",
    ],
)

theorem_test(
    name = "register_alloc_test",
    tags = ["manual"],
    size = "small",
    crate = ":register_alloc",
)
