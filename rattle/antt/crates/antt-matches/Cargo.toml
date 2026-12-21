# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The compiler of pattern matches to eliminators, sealed from core terms: all its code is generic over one trait, Sem, and it names neither antt-terms nor antt-text nor antt-elab (the matches specification, section 19).
[package]
name = "antt-matches"
edition.workspace = true
publish.workspace = true

# No dependency, of this workspace or of any other: that is the seal (19.1, 1). With no path to the
# kernel's or the elaborator's types in this crate's graph, "the deciding code cannot see a term"
# is the same as "this crate compiles".
[lints]
workspace = true
