# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:antt.bzl", "antt_library")

antt_library(
    name = "arithmetic",
    deps = [
        "//compiler/backend/refinement/model/source:x86",
        "//compiler/backend/refinement/model/words",
        "//compiler/base/lists",
        "//compiler/lemmas",
        "//logic/semantics/denotation",
        "//logic/semantics/integers",
        "//logic/semantics/language",
    ],
)
