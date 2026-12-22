# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

program_test(
    name = "processors",
    # The interpreter doesn't have this system call.
    interpret = False,
    deps = ["//library/std"],
)
