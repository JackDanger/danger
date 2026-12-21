# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The data that the parts of the elaborator hand each other (docs/elaborator/crates.md).
[package]
name = "antt-tree"
edition.workspace = true
publish.workspace = true

[dependencies]
antt-matches = { path = "../antt-matches" }

# Named for this crate, so that no two packages have a target of one name.
[[test]]
name = "antt_tree_tree"
path = "tests/tree.rs"

[lints]
workspace = true
