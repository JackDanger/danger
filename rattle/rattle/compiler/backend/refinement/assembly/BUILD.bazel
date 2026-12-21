# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "assembly_theory",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:backend_logic",
    threads = 8,
    deps = [
        "//compiler/backend/refinement/x86:x86_processor",
        "//compiler/backend/x86/assembler/theory:assembler_theory",
        "//compiler/backend/x86/encode/parts",
        "//compiler/backend/x86/inst:x64",
        "//compiler/backend/x86/machine",
        "//compiler/backend/x86/theory/laws:x64_theory",
        "//compiler/backend/x86/theory/performs:x64_performs",
        "//library/std",
    ],
)

theorem_test(
    name = "assembly_theory_test",
    tags = ["manual"],
    size = "small",
    crate = ":assembly_theory",
)
