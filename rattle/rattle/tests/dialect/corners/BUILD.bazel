# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

# Don't regenerate the output with the compiler that it tests.
program_test(
    name = "corners",
    output = "expected.txt",
    # It follows raw pointers, and has no proofs.
    proved = False,
    deps = ["//library/std"],
)
