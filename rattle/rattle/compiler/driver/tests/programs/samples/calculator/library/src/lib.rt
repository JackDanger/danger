// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A small language of integers: parsed, simplified, compiled for a stack machine and run.

mod machine;
mod parse;
mod simplify;

pub use collections::{List, Map, Output, mix, read_all};
pub use machine::{Code, Fault, compile, run};
pub use parse::{Names, Parser};
pub use simplify::{Counter, Visitor, simplify, walk};

#[derive(Clone, Copy)]
pub enum Operator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    Less,
}

#[derive(Drop)]
pub enum Expression {
    Number(i64),
    Variable(u32),
    Negate(Box<Expression>),
    Binary(Operator, Box<Expression>, Box<Expression>),
    Choose(Box<Expression>, Box<Expression>, Box<Expression>),
}

#[derive(Drop)]
pub enum Line {
    Assign(u32, Expression),
    Print(Expression),
}

/// Numbers wrap around.
pub fn apply(operator: Operator, left: i64, right: i64) -> Option<i64> {
    let (a, b) = (left as u64, right as u64);
    match operator {
        Operator::Add => Some(a.wrapping_add(b) as i64),
        Operator::Subtract => Some(a.wrapping_sub(b) as i64),
        Operator::Multiply => Some(a.wrapping_mul(b) as i64),
        Operator::Divide => if right > 0 { Some(left / right) } else { None },
        Operator::Remainder => if right > 0 { Some(left % right) } else { None },
        Operator::Less => Some(if left < right { 1 } else { 0 }),
    }
}
