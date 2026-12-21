# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The `processor` of each crate with code for AVX-512, and of the programs above it."""

PROCESSOR = select({
    "//examples/zlib:assembly": "x86-64-v4+vbmi2+vnni+vpopcntdq",
    "//conditions:default": "",
})
