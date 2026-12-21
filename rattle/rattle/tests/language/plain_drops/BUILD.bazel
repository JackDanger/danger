# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "program_test")

# Don't regenerate an output with the compiler that it tests.
program_test(
    name = "counted",
    srcs = ["counted.rt"],
    const_eval = True,
    optimize_too = True,
    output = "counted.stdout",
    root = "counted.rt",
    deps = ["//library/std"],
)

program_test(
    name = "parts",
    srcs = ["parts.rt"],
    const_eval = True,
    optimize_too = True,
    output = "parts.stdout",
    root = "parts.rt",
    deps = ["//library/std"],
)

program_test(
    name = "projected",
    srcs = ["projected.rt"],
    optimize_too = True,
    root = "projected.rt",
    deps = ["//library/std"],
)

program_test(
    name = "shown",
    srcs = ["shown.rt"],
    const_eval = True,
    optimize_too = True,
    output = "shown.stdout",
    root = "shown.rt",
    deps = ["//library/std"],
)

program_test(
    name = "bounds",
    srcs = ["bounds.rt"],
    optimize_too = True,
    root = "bounds.rt",
    deps = ["//library/std"],
)

program_test(
    name = "cleared",
    srcs = ["cleared.rt"],
    optimize_too = True,
    output = "cleared.stdout",
    root = "cleared.rt",
    deps = ["//library/std"],
)
