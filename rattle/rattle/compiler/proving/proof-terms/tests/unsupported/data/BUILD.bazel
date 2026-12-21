# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")

package(default_visibility = ["//compiler/proving/proof-terms/tests/unsupported:__pkg__"])

rattle_library(
    name = "data",
    const_eval = True,
    tags = ["manual"],
    deps = [
        "//compiler/proving/proof-terms/tests/unsupported/data/below",
        "//library/access",
        "//library/std",
    ],
)
