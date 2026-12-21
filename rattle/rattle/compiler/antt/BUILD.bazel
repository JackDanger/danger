# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "antt",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:front_logic",
    rust_deps = ["//compiler/antt-facade"],
    threads = 8,
    deps = [
        "//compiler/antt/accepted",
        "//compiler/base",
        "//compiler/encoding",
        "//compiler/lemmas/goals:goal_lemmas",
        "//compiler/limits",
        "//compiler/pool",
        "//compiler/pool/parallel",
        "//library/heap",
        "//library/std",
    ],
)

theorem_test(
    name = "antt_test",
    tags = ["manual"],
    size = "small",
    crate = ":antt",
)
