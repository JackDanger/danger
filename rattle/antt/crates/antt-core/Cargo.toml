# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A checker with no elaborator: a kernel of your choice checks core texts and checked files again, and prints what a theorem states and rests on.
[package]
name = "antt-core"
edition.workspace = true
publish.workspace = true

[dependencies]
antt-judge = { path = "../../kernels/judge" }
antt-meter = { path = "../antt-meter" }
antt-native = { path = "../antt-native" }
antt-proved = { path = "../../kernels/proved" }
antt-terms = { path = "../antt-terms" }
antt-text = { path = "../antt-text" }
mimalloc.workspace = true

[dev-dependencies]
# for tests/with_elab alone
antt-elab = { path = "../antt-elab" }

# Named for this crate, so that no two packages have a target of one name.
[[test]]
name = "antt_core_alone"
path = "tests/core/main.rs"

[[test]]
name = "antt_core_with_elab"
path = "tests/with_elab/main.rs"

[lints]
workspace = true
