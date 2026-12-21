# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")
load("//tests:defs.bzl", "theorem_test")

rattle_library(
    name = "flat_emission",
    proves_on_build = False,
    const_eval = True,
    logic = "//compiler:backend_logic",
    threads = 8,
    deps = [
        "//compiler/backend/codegen/baseline/refinement:x64_refinement",
        "//compiler/backend/codegen/common/interface:o3_interface",
        "//compiler/backend/codegen/optimizing/emission/bytes:o3_bytes",
        "//compiler/backend/codegen/optimizing/emission/theory:o3_emission",
        "//compiler/backend/codegen/optimizing/ir/mid",
        "//compiler/backend/codegen/optimizing/run:wide_run",
        "//compiler/backend/codegen/optimizing/x86/theory/layout:x64_layout_theory",
        "//compiler/backend/codegen/quick/ir:flat_ir",
        "//compiler/backend/codegen/quick/machine:flat_machine",
        "//compiler/backend/codegen/quick/rules:flat_rules",
        "//compiler/backend/codegen/quick/stages:flat_stages",
        "//compiler/backend/object",
        "//compiler/backend/refinement/x86:x86_processor",
        "//compiler/backend/x86/assembler",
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
    name = "flat_emission_test",
    tags = ["manual"],
    size = "small",
    crate = ":flat_emission",
)
