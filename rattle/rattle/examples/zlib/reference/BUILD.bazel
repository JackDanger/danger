# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_binary")

rattle_binary(
    name = "reference",
    fallback = False,
    o3 = True,
    whole_program = True,
    deps = [
        "//examples/zlib/cli",
        "//examples/zlib/format",
        "//library/std",
    ],
)
