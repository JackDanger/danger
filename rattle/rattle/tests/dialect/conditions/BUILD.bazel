# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

program_test(
    name = "conditions",
    crate_features = ["loud"],
    output = "expected.txt",
    deps = [
        "//library/std",
        "//tests/dialect/conditions/gauges",
    ],
)
