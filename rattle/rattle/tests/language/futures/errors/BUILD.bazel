# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "errors_test")

[
    errors_test(
        name = src.removesuffix(".rt") + "_test",
        size = "small",
        src = src,
        expected = src.removesuffix(".rt") + ".stderr",
        deps = [
            "//library/core",
            "//tests/language/futures/tasks",
        ],
    )
    for src in glob(["*.rt"])
]
