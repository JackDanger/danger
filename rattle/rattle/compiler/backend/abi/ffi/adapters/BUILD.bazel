# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "adapters",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:front_logic",
    threads = 8,
    deps = [
        "//compiler/backend/abi/ffi/foreign",
        "//compiler/backend/abi/layout",
        "//compiler/backend/object",
        "//compiler/backend/x86/assembler",
        "//compiler/base",
        "//compiler/encoding",
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/limits",
        "//compiler/mir",
        "//library/std",
    ],
)

theorem_test(
    name = "adapters_test",
    tags = ["manual"],
    size = "small",
    crate = ":adapters",
)
