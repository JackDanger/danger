# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Terms, tables and the doors to a kernel. A kernel's yes rests on these too.
[package]
name = "antt-terms"
edition.workspace = true
publish.workspace = true

# One dependency, and devloop.sh checks that it stays the only one: the append-only tables under the term arena.
[dependencies]
antt-appendvec = { path = "../antt-appendvec" }

# a program of its own, not a libtest harness: it runs itself under an address-space limit (tests/no_room_for_the_large_stack.rs)
[[test]]
name = "no_room_for_the_large_stack"
harness = false

[lints]
workspace = true
