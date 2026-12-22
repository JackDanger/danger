// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::{Expression, Operator, apply};
use collections::List;

#[derive(Clone, Copy)]
pub enum Code {
    Push(i64),
    Load(u32),
    Apply(Operator),
    JumpIfZero(usize),
    Jump(usize),
}

#[derive(Clone, Copy)]
pub enum Fault {
    Division,
    Unset(u32),
    Empty,
}

pub fn compile(expression: &Expression, code: &mut List<Code>) {
    match expression {
        Expression::Number(value) => code.push(Code::Push(*value)),
        Expression::Variable(number) => code.push(Code::Load(*number)),
        Expression::Negate(inner) => {
            code.push(Code::Push(0));
            compile(inner, code);
            code.push(Code::Apply(Operator::Subtract));
        }
        Expression::Binary(operator, left, right) => {
            compile(left, code);
            compile(right, code);
            code.push(Code::Apply(*operator));
        }
        Expression::Choose(test, first, second) => {
            compile(test, code);
            let to_second = code.len();
            code.push(Code::JumpIfZero(0));
            compile(first, code);
            let to_end = code.len();
            code.push(Code::Jump(0));
            let second_start = code.len();
            code.set(to_second, Code::JumpIfZero(second_start));
            compile(second, code);
            let end = code.len();
            code.set(to_end, Code::Jump(end));
        }
    }
}

fn pop(stack: &mut List<i64>) -> Result<i64, Fault> {
    match stack.pop() {
        Some(value) => Ok(value),
        None => Err(Fault::Empty),
    }
}

pub fn run(code: &List<Code>, variables: &List<Option<i64>>) -> Result<i64, Fault> {
    let mut stack = List::new();
    let mut next = 0;
    while next < code.len() {
        let step = code.get(next);
        next += 1;
        match step {
            Code::Push(value) => stack.push(value),
            Code::Load(number) => match variables.get(number as usize) {
                Some(value) => stack.push(value),
                None => return Err(Fault::Unset(number)),
            },
            Code::Apply(operator) => {
                let right = pop(&mut stack)?;
                let left = pop(&mut stack)?;
                let Some(value) = apply(operator, left, right) else {
                    return Err(Fault::Division);
                };
                stack.push(value);
            }
            Code::JumpIfZero(target) => {
                if pop(&mut stack)? == 0 {
                    next = target;
                }
            }
            Code::Jump(target) => next = target,
        }
    }
    pop(&mut stack)
}
