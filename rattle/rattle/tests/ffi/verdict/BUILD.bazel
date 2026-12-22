# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("//tests:defs.bzl", "program_test")

cc_library(
    name = "helpers",
    srcs = ["helpers.c"],
)

program_test(
    name = "verdict",
    axioms = ["verdict"],
    cc_deps = [":helpers"],
    const_eval = True,
    interpret = False,
    optimize_too = True,
    rust_deps = [],
    deps = ["//library/std"],
)
