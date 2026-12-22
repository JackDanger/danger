# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:logic.bzl", "logic_test")
load("//bazel:rules.bzl", "rattle_library")

rattle_library(
    name = "imports",
    deps = ["//library/std"],
)

logic_test(
    name = "statics_test",
    compiler = "//bazel:rattle",
    data = ["//tests/prover:steps.sh"],
    program = "statics.sh",
)
