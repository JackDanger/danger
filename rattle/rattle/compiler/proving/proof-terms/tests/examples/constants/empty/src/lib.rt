// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that hold an empty collection, and no cell.

static NO_NAME: String = String::new();

static NO_BYTES: (u8, Vec<u8>) = (1, Vec::new());

pub fn or_no_name(name: Option<&String>) -> &String {
    name.unwrap_or(&NO_NAME)
}

pub fn no_bytes() -> &'static Vec<u8> {
    &NO_BYTES.1
}
