# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//examples/zlib:processor.bzl", "PROCESSOR")

rattle_library(
    name = "blocks",
    processor = PROCESSOR,
    deps = [
        "//examples/zlib/bytes",
        "//examples/zlib/common",
        "//examples/zlib/format",
        "//examples/zlib/lemmas",
        "//library/std",
    ],
)
