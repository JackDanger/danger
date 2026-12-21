# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("//tests:defs.bzl", "program_test")

cc_library(
    name = "values_c",
    srcs = ["values.c"],
)

program_test(
    name = "values",
    cc_deps = [":values_c"],
    interpret = False,
    optimize_too = True,
    proved = False,
    deps = ["//library/std"],
)
