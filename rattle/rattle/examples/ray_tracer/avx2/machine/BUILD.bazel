# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_library")

rattle_library(
    name = "machine",
    target_compatible_with = select({
        "//examples/ray_tracer:is_wide": ["@platforms//:incompatible"],
        "//conditions:default": [],
    }),
    deps = [
        "//examples/ray_tracer/kernel",
        "//examples/ray_tracer/routine",
    ],
)
