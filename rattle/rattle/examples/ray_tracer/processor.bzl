# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The `processor` of the kernel, and of the programs above it."""

PROCESSOR = select({
    "//examples/ray_tracer:is_wide": "x86-64-v4+vbmi2+vnni+vpopcntdq",
    "//conditions:default": "",
})
