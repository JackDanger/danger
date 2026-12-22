// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A compiler from expressions to Linux programs for x86.
//!
//! The theorem is the contract of `compile`. A contract can't call a function `f`, so it names
//! `twin.f`, which the contract of `f` ties to what `f` returns.

#![total]

mod assembler;
mod elf;
mod evaluate;
pub mod expr;
mod link;

use evaluate::evaluate;
use expr::Expr;
use link::link;

ghost { from Rattle.exprc.specs.Process use Prints };
ghost { use Rattle.exprc.specs.Twins as twin };

/// What a compiled program should print.
pub fn interpret(expr: &Expr) -> String
    ensures { result ≡ twin.interpret expr.now }
{
    let mut text = expr.eval().cast_signed().to_string();
    text.push('\n');
    text
}

pub fn compile(expr: Expr) -> Vec<u8>
    ensures { Prints result (twin.interpret expr) }
{
    link(&evaluate(expr))
}
