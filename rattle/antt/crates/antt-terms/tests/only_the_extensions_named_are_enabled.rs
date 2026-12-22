// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A set of native extensions holds what was selected and nothing else.
//! The shipped registry cannot show a slip here: its
//! second extension requires its first, so every set it can make is a prefix. This registry has
//! three that are independent.

use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};

#[derive(Debug)]
struct Named(&'static str);

impl NativeExtension for Named {
    fn name(&self) -> &'static str {
        self.0
    }
    fn summary(&self) -> &'static str {
        "a test extension"
    }
}

static A: Named = Named("a");
static B: Named = Named("b");
static C: Named = Named("c");
static ALL: [ExtensionRef; 3] = [&A, &B, &C];

#[test]
fn the_last_of_three_enabled_alone_is_listed_alone() {
    let registry = NativeRegistry::new(&ALL);
    let last = registry.select("c").expect("a known name");
    assert!(!last.contains("a") && !last.contains("b") && last.contains("c"));
    assert_eq!(last.names(), ["c"]);
    assert_ne!(last, registry.select("a,b,c").expect("known names"));
}
