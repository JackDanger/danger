# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//tests:defs.bzl", "errors_test", "program_test")

program_test(
    name = "linear",
    status = 7,
    deps = ["//library/std"],
)

errors_test(
    name = "leaks_test",
    src = "leaks.rt",
    expected = "leaks.stderr",
    deps = [
        "//library/core",
        "//library/std",
    ],
)

errors_test(
    name = "lent_test",
    src = "lent.rt",
    expected = "lent.stderr",
    deps = [
        "//library/core",
        "//library/std",
    ],
)
