# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

program_test(
    name = "variables",
    crate_env = {
        "EMPTY": "",
        "GREETING": "a \"b\" = c",
    },
    output = "expected.txt",
    deps = ["//library/std"],
)
