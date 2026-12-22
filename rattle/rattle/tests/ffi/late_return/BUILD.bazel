# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("//tests:defs.bzl", "program_test")

cc_library(
    name = "callers",
    srcs = ["callers.c"],
)

program_test(
    name = "late_return",
    cc_deps = [":callers"],
    interpret = False,
    proved = False,
    deps = [
        "//library/access",
        "//library/std",
    ],
)
