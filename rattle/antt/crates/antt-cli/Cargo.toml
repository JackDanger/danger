# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The commands of the program antt, for a main that chooses the allocator and the kernel.
[package]
name = "antt-cli"
edition.workspace = true
publish.workspace = true

[dependencies]
antt-elab = { path = "../antt-elab" }
antt-ide = { path = "../antt-ide" }
antt-lsp = { path = "../antt-lsp" }
# the limit on what the process holds
antt-meter = { path = "../antt-meter" }
# the native extensions compiled into this binary:
# main builds the registry from its list
antt-native = { path = "../antt-native" }
# the process calls that the binary makes itself (an exit at once, whether a process is alive, the exit status at want of memory):
# the second crate with unsafe code, never the kernel's
antt-process-sys = { path = "../antt-process-sys" }
antt-terms = { path = "../antt-terms" }
# the report is one JSON document (docs/elaborator/s7-report-and-formatter.md §7.1)
serde_json.workspace = true
antt-text = { path = "../antt-text" }

[lib]
doctest = false

[lints]
workspace = true
