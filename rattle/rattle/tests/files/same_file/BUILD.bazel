# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("@rules_shell//shell:sh_test.bzl", "sh_test")
load("//bazel:rules.bzl", "rattle_binary")

rattle_binary(
    name = "same_file",
    deps = ["//library/std"],
)

sh_test(
    name = "run_test",
    size = "small",
    srcs = ["run.sh"],
    args = ["$(rootpath same_file)"],
    data = ["same_file"],
    tags = [
        "runs_program",
    ],
)
