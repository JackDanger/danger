// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's native extensions — the implementations of the kernel's
//! [`NativeExtension`](antt_terms::native::NativeExtension) trait, one module each, and the
//! list [`ALL`] the `antt` binary builds its registry from.
//! Such implementations may be compiled into `antt`, in a clearly separated module — this crate is that module: the
//! kernel crate takes no dependency for them and this one carries whatever they need.
//!
//! What exists: `nat`, whole; `char` and `string`;
//! and `list`'s identity
//! alone (name, requirement, the `--help` line), which binds no type and changes no verdict.
//! What an extension owes, and how to write one: `docs/native-extensions.md`.
//! Adding an extension is a module here whose `comes_with_antt` is true, an entry in [`ALL`], and a decision record; the
//! registry refuses a second extension of the same name when the binary starts
//! (`NativeRegistry::new`).

// (Cargo's lint table says so too, for the whole workspace. A build that does not go through Cargo never reads that table,
// and Rattle's Bazel build compiles this crate: `docs/packaging.md` section 7.)
#![forbid(unsafe_code)]

use antt_terms::native::ExtensionRef;

pub mod char;
pub mod list;
pub mod nat;
pub mod string;

/// Every extension this build offers, in the order `--help` lists them and a session's enabled
/// set iterates them — an immutable list of which a program builds its registry
/// (`NativeRegistry::new(ALL)`).
pub const ALL: &[ExtensionRef] = &[&nat::Nat, &list::List, &char::Char, &string::Text];

#[cfg(test)]
mod tests {
    use antt_terms::native::NativeRegistry;

    #[test]
    fn the_shipped_list_is_a_valid_registry() {
        // unique, well-spelled names and satisfiable requirements — NativeRegistry::new panics
        // otherwise, and this is where that should surface
        let r = NativeRegistry::new(super::ALL);
        assert_eq!(r.names(), ["nat", "list", "char", "string"]);
        assert_eq!(r.select("nat,list").unwrap().names(), ["nat", "list"]);
        assert!(r.select("list").is_err(), "list requires nat");
    }
}
