# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

# With no arguments it fails. The interpreter has no files.
program_test(
    name = "named",
    interpret = False,
    status = 2,
    deps = ["//library/std"],
)
