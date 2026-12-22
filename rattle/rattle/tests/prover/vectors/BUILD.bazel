# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:logic.bzl", "logic_test")
load("//tests:defs.bzl", "program_test")

program_test(
    name = "vectors",
    optimize_too = True,
    status = 10,
)

logic_test(
    name = "wrong_test",
    size = "large",
    compiler = "//bazel:rattle",
    data = glob(["*/*"]) + [
        "//library/core:core_files",
        "//tests/prover:steps.sh",
    ],
    program = "wrong.sh",
)
