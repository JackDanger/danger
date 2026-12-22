# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The prelude's tactics: from a call's task to its answer (docs/elaborator/crates.md).
[package]
name = "antt-tactics"
edition.workspace = true
publish.workspace = true

[dependencies]
antt-refiner = { path = "../antt-refiner" }
antt-tree = { path = "../antt-tree" }
antt-values = { path = "../antt-values" }
num-bigint.workspace = true

[dev-dependencies]
antt-judge = { path = "../../kernels/judge" }

# Named for this crate, so that no two packages have a target of one name.
[[test]]
name = "antt_tactics_calls"
path = "tests/calls.rs"

[lints]
workspace = true
