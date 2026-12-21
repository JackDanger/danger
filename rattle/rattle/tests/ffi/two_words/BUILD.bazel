# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("//tests:defs.bzl", "program_test")

cc_library(
    name = "turns",
    srcs = ["turns.c"],
)

program_test(
    name = "two_words",
    cc_deps = [":turns"],
    interpret = False,
    optimize_too = True,
    proved = False,
    deps = ["//library/std"],
)
