#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Prints a crate whose one constant is the standard input, which has no quotes or backslashes.

echo '#![dialect(Rust)]'
printf 'pub const HASHES: &str = "'
cat
echo '";'
