# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "errors_test")

errors_test(
    name = "refused_test",
    size = "small",
    src = "refused.rt",
    expected = "refused.stderr",
    deps = [
        "//library/core",
        "//library/std",
    ],
)
