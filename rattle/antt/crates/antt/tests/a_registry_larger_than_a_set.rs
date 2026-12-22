// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A set of native extensions has a fixed number of places, one for each extension of its registry, and
//! what a session trusts is read off the set. In a larger
//! registry some name would have no place of its own. So a registry with more extensions than a set has
//! places is refused when it is made, as the documentation of its constructor says under "Panics". The
//! shipped registry is far below that number: only a host's own registry can ask.

use antt_terms::native::{ExtensionRef, MAX_EXTENSIONS, NativeExtension, NativeRegistry};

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

/// `n` extensions that require nothing: `e0`, `e1`, …
fn extensions(n: usize) -> &'static [ExtensionRef] {
    let all = (0..n).map(|k| {
        let name: &'static str = format!("e{k}").leak();
        let extension: ExtensionRef = Box::leak(Box::new(Named(name)));
        extension
    });
    all.collect::<Vec<_>>().leak()
}

/// In a full registry the last extension has a place of its own. One extension more is refused.
#[test]
fn a_full_registry_is_made_and_one_more_is_refused() {
    let full = NativeRegistry::new(extensions(MAX_EXTENSIONS));
    let last = format!("e{}", MAX_EXTENSIONS - 1);
    let set = full.select(&last).expect("a known name");
    assert_eq!(
        set.names(),
        [last.as_str()],
        "the last of a full registry, selected alone"
    );

    let Err(refusal) = std::panic::catch_unwind(|| {
        NativeRegistry::new(extensions(MAX_EXTENSIONS + 1));
    }) else {
        panic!(
            "a registry of {} extensions was made, and a set has {MAX_EXTENSIONS} places",
            MAX_EXTENSIONS + 1
        )
    };
    let words = refusal.downcast_ref::<String>().expect("a message");
    let names = |n: usize| words.contains(&n.to_string());
    assert!(
        names(MAX_EXTENSIONS + 1) && names(MAX_EXTENSIONS),
        "refused, but the words do not name both its size and the places of a set: {words}"
    );
}
