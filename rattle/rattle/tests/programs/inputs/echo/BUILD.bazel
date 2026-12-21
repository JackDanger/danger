# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

program_test(
    name = "echo",
    arguments = [
        "one",
        "",
        "two words",
    ],
    interpret = False,
    output = "output.txt",
    deps = ["//library/std"],
)
