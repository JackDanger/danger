# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("@rules_shell//shell:sh_test.bzl", "sh_test")
load("//bazel:rules.bzl", "rattle_binary")

rattle_binary(
    name = "cli",
    logic = "//examples/exprc:with_x86",
    deps = [
        "//examples/exprc",
        "//library/std",
    ],
)

sh_test(
    name = "run_test",
    size = "small",
    srcs = ["run.sh"],
    args = ["$(rootpath :cli)"],
    data = [":cli"],
    tags = [
        "runs_program",
    ],
)
