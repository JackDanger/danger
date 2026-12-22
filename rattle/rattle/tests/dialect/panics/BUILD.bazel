# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "PANICKED", "program_test")

[
    program_test(
        name = src.removesuffix(".rt"),
        srcs = [src],
        root = src,
        status = PANICKED,
    )
    for src in glob(["*.rt"])
]
