// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![total]

macro_rules! spins {
    (#[$mark:ident] $($name:ident)*) => { $(#[$mark] fn $name() { loop {} })* };
}

spins!(#[partial] one other);

// A macro of this crate may cancel the crate's mark on its own function, but not on its caller's.

macro_rules! adds {
    ($name:ident) => { #[partial] fn $name() {} };
}

adds!(by_itself);

macro_rules! nests {
    ($name:ident) => { spins!(#[partial] $name); };
    ($mark:ident $name:ident) => { spins!(#[$mark] $name); };
}

nests!(by_another_macro);
nests!(partial by_a_bare_word);

macro_rules! moves {
    (#[$mark:ident] $first:item $second:item) => { $first #[$mark] $second };
}

moves! { #[partial] fn marked() {} fn unmarked() {} }
moves! { #[partial] struct Marked; fn after_a_type() {} }

macro_rules! borrows {
    (fn $name:ident($mark:ident: u8) {}) => { #[$mark] fn $name(_: u8) {} };
}

borrows! { fn by_a_parameter(partial: u8) {} }

macro_rules! hides {
    (fn $name:ident($mark:ident: u8) {}) => { mod inner { spins!(#[$mark] $name); } };
}

hides! { fn by_a_module(partial: u8) {} }

// Nor is any other mark passed on.
spins!(#[unconfined] does_any_io);

// A mark of its own doesn't let it write its caller's.

macro_rules! mixes {
    ($mark:ident) => { #[partial] fn own() {} #[$mark] fn by_a_word() {} };
}

mixes!(partial);
