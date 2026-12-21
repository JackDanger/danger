# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# What a session's kernel holds, as the bytes under antt's content hashes: for checkers outside antt.
[package]
name = "antt-export"
edition.workspace = true
publish.workspace = true

# The LIBRARY uses the kernel's PUBLIC API and antt-text's content hashes (antt_text::digest), and nothing else:
# no line of antt-terms is for this crate, and nothing of antt depends on it. The COMMAND (src/main.rs) needs a session to write
# out, so it also links the core text's front end, the elaborator, the native extensions for --natives, and antt's allocator.
[dependencies]
antt-elab = { path = "../antt-elab" }
antt-native = { path = "../antt-native" }
antt-terms = { path = "../antt-terms" }
antt-text = { path = "../antt-text" }
mimalloc.workspace = true

# Named for this crate, so that no two packages have a target of one name.
[[test]]
name = "antt_export_command"
path = "tests/command.rs"

[[test]]
name = "antt_export_parts"
path = "tests/parts.rs"

[[test]]
name = "antt_export_vectors"
path = "tests/vectors.rs"

[lints]
workspace = true
