# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# antt's surface language: lexer, layout, parser, formatter, scope checking and elaboration into kernel terms — outside the trusted base.
[package]
name = "antt-elab"
edition.workspace = true
publish.workspace = true

[dependencies]
# the layouts of the files that the cache writes and reads
antt-bytes = { path = "../antt-bytes" }
antt-formats = { path = "../antt-formats" }
# the language-server seam this crate's `ide` module implements for surface files
antt-ide = { path = "../antt-ide" }
# the kernel that decides what is admitted (docs/kernel/judge.md)
antt-judge = { path = "../../kernels/judge" }
antt-matches = { path = "../antt-matches" }
# the core of the elaborator, its tactics, its values and the data that it reads and gives back (docs/elaborator/crates.md)
antt-refiner = { path = "../antt-refiner" }
antt-tactics = { path = "../antt-tactics" }
# everything elaborated enters the kernel through its front door and is re-checked there
antt-terms = { path = "../antt-terms" }
# the refused-character set is shared with the core format's lexer, and elaborated terms are
# printed with the core format's printer
antt-text = { path = "../antt-text" }
antt-tree = { path = "../antt-tree" }
antt-values = { path = "../antt-values" }
# the project file (docs/packaging.md §3.3) is JSON — the same dependency the language server
# already carries for its wire format
serde_json.workspace = true

# the second opinion of tools/cfg/recheck.toml
[target.'cfg(antt_recheck)'.dependencies]
antt-proved = { path = "../../kernels/proved" }

# a program of its own, not a libtest harness: it judges how a process ENDS (tests/uncaught_limit.rs)
[[test]]
name = "uncaught_limit"
harness = false

# Named for this crate, so that no two packages have a target of one name.
[[test]]
name = "antt_elab_our_tactics_from_outside"
path = "tests/our_tactics_from_outside.rs"

[lints]
workspace = true
