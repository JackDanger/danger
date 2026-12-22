# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# antt's native extensions (naturals of any size, native lists) behind the kernel's NativeExtension trait — compiled in, enabled per run by --allow-native-ext or per project by its file's "native-extensions", outside the kernel crate so their dependencies stay out of the trusted base's.
[package]
name = "antt-native"
edition.workspace = true
publish.workspace = true

# The kernel names the trait; this crate implements it and carries the extensions' third-party
# dependencies through the root [workspace.dependencies] allowlist — the kernel crate itself
# keeps none and sees a native value only as opaque canonical bytes.
[dependencies]
antt-terms = { path = "../antt-terms" }
# how a quoted text is read and written, for `char`'s and `string`'s literals
antt-text = { path = "../antt-text" }
# large integers for `nat`
num-bigint.workspace = true

[lints]
workspace = true
