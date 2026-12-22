# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

program_test(
    name = "own_supertraits",
    output = "expected.txt",
    # The trait's associated type has a bound that leads back to it.
    proved = False,
    deps = ["//library/std"],
)
