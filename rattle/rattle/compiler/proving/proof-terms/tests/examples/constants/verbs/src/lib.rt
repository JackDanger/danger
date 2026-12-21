// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that holds private types, for `allowed` to compute constants of.

#[derive(Clone, Copy)]
struct Code([u8; 2]);

#[derive(Clone, Copy)]
enum Kind {
    Get,
    Other(Code),
}

#[derive(Clone, Copy)]
pub struct Verb(Kind);

pub const GET: Verb = Verb(Kind::Get);

pub const fn other(code: [u8; 2]) -> Verb {
    Verb(Kind::Other(Code(code)))
}
