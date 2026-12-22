# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//bazel:rules.bzl", "rattle_test")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "switches_tests",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:backend_logic",
    deps = [
        "//compiler/backend/abi/layout",
        "//compiler/backend/codegen/baseline:x64_backend",
        "//compiler/backend/codegen/optimizing/worker:o3_worker",
        "//compiler/base",
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/limits",
        "//compiler/mir",
        "//library/std",
    ],
)

theorem_test(
    name = "switches_tests_test",
    tags = ["manual"],
    size = "small",
    crate = ":switches_tests.tests",
)

rattle_test(
    name = "switches_tests_run",
    args = ["600"],
    const_eval = True,
    crate = ":switches_tests",
    proved = False,
)
