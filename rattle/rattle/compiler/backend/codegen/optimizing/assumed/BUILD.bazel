# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "assumed",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:front_logic",
    deps = [
        "//compiler/backend/codegen/optimizing/run:wide_run",
        "//compiler/backend/codegen/optimizing/theory/middle/simplify:simplify_theory",
        "//library/std",
    ],
)

theorem_test(
    name = "assumed_test",
    tags = ["manual"],
    size = "small",
    crate = ":assumed",
)
