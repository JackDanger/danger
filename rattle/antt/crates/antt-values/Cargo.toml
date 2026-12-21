# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The values of the elaborator: a copy of antt-judge's evaluator, with blanks (docs/elaborator/crates.md).
[package]
name = "antt-values"
edition.workspace = true
publish.workspace = true

[dependencies]
# mmap, madvise, munmap, getrlimit and sysconf, in src/raw.rs
libc.workspace = true
# numerals that no word holds
num-bigint.workspace = true

[dev-dependencies]
antt-judge = { path = "../../kernels/judge" }

# Named for this crate, so that no two packages have a target of one name.
[[test]]
name = "antt_values_machine"
path = "tests/machine.rs"

[[test]]
name = "antt_values_places"
path = "tests/places.rs"

[lints]
workspace = true
