# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

# Don't regenerate the output with the compiler that it tests.
program_test(
    name = "field_order",
    const_eval = True,
    output = "expected.txt",
    deps = [
        "//library/std",
        "//tests/dialect/field_order/held",
    ],
)
