// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// These calls are expanded only after the macros around them, and still can't write a contract.

macro_rules! named {
    ($name:ident $body:block) => { fn $name() requires { ⊥ } $body };
}

macro_rules! in_module {
    (fn $name:ident() $body:block) => { mod inner { named!($name $body); } };
}

in_module!(fn through_a_module() {});

macro_rules! forge {
    ($name:ident $fragment:ident) => {
        macro_rules! forged { ($as:$fragment) => { #[$as] fn $name() {} }; }
    };
}

forge!(by_a_written_macro path);
forged!(partial);

fn main() {}
