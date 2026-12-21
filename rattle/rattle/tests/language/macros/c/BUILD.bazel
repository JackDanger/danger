# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

program_test(
    name = "c",
    # It owes goals, and has no proofs.
    proved = False,
    status = 143,
    deps = [
        "//library/std",
        "//tests/language/macros/b",
    ],
)
