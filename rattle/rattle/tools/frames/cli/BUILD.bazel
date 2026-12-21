# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:rules.bzl", "rattle_binary")

# Not proved, so run it only in a sandbox.
rattle_binary(
    name = "frames",
    const_eval = True,
    proved = False,
    deps = [
        "//compiler/base",
        "//library/std",
        "//tools/frames/records:frame_records",
    ],
)
