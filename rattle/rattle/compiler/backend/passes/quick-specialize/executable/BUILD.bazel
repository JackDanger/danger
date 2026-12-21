# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "specialized",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:logic",
    threads = 4,
    deps = [
        "//compiler/backend/abi/tables",
        "//compiler/backend/abi/tables/linking:table_linking",
        "//compiler/backend/abi/tables/recipes",
        "//compiler/backend/build/beside",
        "//compiler/backend/codegen",
        "//compiler/backend/codegen/baseline/refinement:x64_refinement",
        "//compiler/backend/codegen/common/linking:x64_linking",
        "//compiler/backend/link",
        "//compiler/backend/object",
        "//compiler/backend/passes/common/executable:inlined",
        "//compiler/backend/passes/prune/executable:pruned",
        "//compiler/backend/passes/quick-specialize/passes:specializer_passes",
        "//compiler/backend/passes/statics/executable:folded",
        "//compiler/backend/refinement/linux",
        "//compiler/backend/runtime",
        "//compiler/backend/runtime/theory:runtime_theory",
        "//compiler/mir",
        "//library/std",
    ],
)

theorem_test(
    name = "specialized_test",
    tags = ["manual"],
    size = "small",
    crate = ":specialized",
)
