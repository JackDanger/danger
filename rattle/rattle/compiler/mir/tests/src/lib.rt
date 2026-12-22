// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Uses `mir` from another crate, as a pass would.
//!
//! The tests also check which bytes decoding refuses.

#![targets("x86_64-linux")]
#![dialect(Rust)]

ghost { from Rattle.mir.specs.Bodies use arms_with, body_of };
ghost { from Rattle.mir.specs.Size use arms_size, body_size };

use mir::{Arm, Body, List, Statement};

mod raw;
#[cfg(test)]
mod tests;

pub use raw::Raw;

/// A small pass, proved equal to a function on the syntax.
pub fn body_size(body: Body) -> u32
    ensures { result ≡ body_size (body_of body) }
{
    let mut total = 0;
    for statement in body {
        let inner = match statement {
            Statement::WithStorage(_, _, inner)
            | Statement::Block(inner)
            | Statement::Loop(inner) => body_size(inner),
            Statement::WithWitness(_, _, _, _, inner) => body_size(inner),
            Statement::Cond(_, on_true, on_false) => add(body_size(on_true), body_size(on_false)),
            Statement::Switch(_, arms, otherwise) => arms_size(arms, otherwise),
            _ => 0,
        };
        total = add(total, add(1, inner));
    }
    total
}

fn arms_size<'a>(arms: List<'a, Arm<'a>>, otherwise: Body<'a>) -> u32
    ensures { result ≡ arms_size (arms_with body_of arms otherwise) }
{
    let mut total = 0;
    for arm in arms {
        total = add(total, body_size(arm.body));
    }
    add(total, body_size(otherwise))
}

fn add(a: u32, b: u32) -> u32
    ensures { result ≡ a + b }
{
    a.checked_add(b).expect("too many statements")
}
