# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:proofs.bzl", "rattle_logic")
load("//bazel:rules.bzl", "rattle_library")

rattle_logic(
    name = "logic",
    libraries = {"//tests/prover/libraries/dozens": "Dozens"},
)

rattle_library(
    name = "carton",
    logic = ":logic",
    visibility = ["//tests/prover/libraries:__subpackages__"],
)
