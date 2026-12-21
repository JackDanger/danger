# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_binary")
load("//examples/zlib:processor.bzl", "PROCESSOR")

rattle_binary(
    name = "driver",
    fallback = False,
    o3 = True,
    processor = PROCESSOR,
    whole_program = True,
    deps = [
        "//examples/zlib:codec",
        "//examples/zlib/zip",
        "//library/std",
    ],
)
