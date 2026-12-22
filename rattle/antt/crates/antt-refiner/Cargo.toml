# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The core of the elaborator: from the tree of a group to what the kernel is given (docs/elaborator/crates.md).
[package]
name = "antt-refiner"
edition.workspace = true
publish.workspace = true

[dependencies]
antt-matches = { path = "../antt-matches" }
antt-tree = { path = "../antt-tree" }
antt-values = { path = "../antt-values" }

[dev-dependencies]
antt-judge = { path = "../../kernels/judge" }

# Named for this crate, so that no two packages have a target of one name.
[[test]]
name = "antt_refiner_groups"
path = "tests/groups.rs"

[lints]
workspace = true
