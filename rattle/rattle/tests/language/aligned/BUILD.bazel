# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

program_test(
    name = "addresses",
    srcs = ["addresses.rt"],
    const_eval = True,
    optimize_too = True,
    output = "addresses.stdout",
    root = "addresses.rt",
    deps = ["//library/std"],
)
