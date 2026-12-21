# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Tests of the compiler's crates."""

load("@rules_shell//shell:sh_test.bzl", "sh_test")
load("//bazel:rules.bzl", "rattle_binary", "rattle_library")

def unit_tests(name, deps, cc_deps = None, **kwargs):
    """Builds the library NAME, whose tests src/main.rt lists. NAME_test runs them."""
    rattle_library(name = name, deps = deps, **kwargs)
    rattle_binary(
        name = name + "_main",
        cc_deps = cc_deps,
        deps = deps + [name, "//compiler/test-harness:test_harness"],
        **kwargs
    )
    sh_test(
        name = name + "_test",
        srcs = ["//compiler/test-harness:run.sh"],
        args = ["$(rootpath %s_main)" % name],
        data = [name + "_main"],
        tags = ["runs_program"],
    )

def printing_test(name, arguments = [], in_source = False, **kwargs):
    """Builds the program NAME. NAME_test checks that, given `arguments`, it prints the package's file stdout.

    With in_source it runs in the package's folder, and may read any source. So its result isn't cached.
    """
    rattle_binary(name = name, **kwargs)
    sh_test(
        name = name + "_test",
        size = "large",
        srcs = ["//compiler/test-harness:compare.sh"],
        args = ["$(rootpath %s)" % name, "$(rootpath stdout)", "in-source" if in_source else "here"] + arguments,
        data = [name, "stdout"],
        tags = ["runs_program"] + (["external"] if in_source else []),
    )
