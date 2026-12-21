// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `list` — lists with a native spine over kernel elements (the design note's §5.5: "native
//! structure, kernel elements" — the element type is a parameter native code never inspects).
//! Will bind a list type of a module of its own and compute length, append, reverse and map
//! natively on list literals; a length is a native natural, hence the requirement. So far: its identity.

use antt_terms::native::NativeExtension;

/// The `list` extension.
#[derive(Debug)]
pub struct List;

impl NativeExtension for List {
    fn name(&self) -> &'static str {
        "list"
    }
    fn comes_with_antt(&self) -> bool {
        true
    }
    fn requires(&self) -> &'static [&'static str] {
        &["nat"]
    }
    fn summary(&self) -> &'static str {
        "a name only so far: it binds no type and computes nothing (planned: lists with a native spine)"
    }
}
