# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# antt-values and antt-refiner share terms from very small sizes on, so that small texts take the ways that only large ones take in other builds.
# Use it from antt's root: cargo build --config tools/cfg/all-shared.toml (or check, clippy, test).
# It says [target] and not [build], because cargo ignores [build] rustflags where a [target] list applies.
[target.'cfg(all())']
rustflags = ["--cfg=antt_all_shared"]
