# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# antt's textual core format: lexer, parser, scope checker into kernel terms, and printing — outside the trusted base.
[package]
name = "antt-text"
edition.workspace = true
publish.workspace = true

[dependencies]
antt-bytes = { path = "../antt-bytes" }
antt-ide = { path = "../antt-ide" }
antt-terms = { path = "../antt-terms" }

[dev-dependencies]
antt-judge = { path = "../../kernels/judge" }

# Named for this crate, so that no two packages have a target of one name.
[[test]]
name = "antt_text_doors"
path = "tests/doors/main.rs"

[lints]
workspace = true
