# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:antt.bzl", "antt_library")

antt_library(
    name = "assembly",
    deps = [
        "//compiler/backend/abi/tables/model",
        "//compiler/backend/abi/tables/runtime",
        "//logic/semantics/denotation",
        "//logic/semantics/ieee",
        "//logic/semantics/integers",
        "//logic/semantics/language",
        "//logic/semantics/trees",
    ],
)
