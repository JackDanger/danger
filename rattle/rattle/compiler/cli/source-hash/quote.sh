#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Prints a crate whose one constant is the standard input.

echo '#![dialect(Rust)]'
echo "pub const HASH: &[u8] = b\"$(cat)\";"
