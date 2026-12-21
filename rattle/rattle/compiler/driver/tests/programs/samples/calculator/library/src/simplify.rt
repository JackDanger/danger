// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::{Expression, Operator, apply};

fn binary(operator: Operator, left: Expression, right: Expression) -> Expression {
    if let (Expression::Number(a), Expression::Number(b)) = (&left, &right) {
        if let Some(value) = apply(operator, *a, *b) {
            return Expression::Number(value);
        }
    }
    match (operator, &right) {
        (Operator::Add, Expression::Number(0)) => left,
        (Operator::Multiply, Expression::Number(1)) => left,
        _ => Expression::Binary(operator, Box::new(left), Box::new(right)),
    }
}

pub fn simplify(expression: Expression) -> Expression {
    match expression {
        Expression::Negate(inner) => match simplify(Box::into_inner(inner)) {
            Expression::Number(value) => Expression::Number((0 as u64).wrapping_sub(value as u64) as i64),
            Expression::Negate(twice) => Box::into_inner(twice),
            other => Expression::Negate(Box::new(other)),
        },
        Expression::Binary(operator, left, right) => {
            binary(operator, simplify(Box::into_inner(left)), simplify(Box::into_inner(right)))
        }
        Expression::Choose(test, first, second) => match simplify(Box::into_inner(test)) {
            Expression::Number(0) => simplify(Box::into_inner(second)),
            Expression::Number(_) => simplify(Box::into_inner(first)),
            other => Expression::Choose(
                Box::new(other),
                Box::new(simplify(Box::into_inner(first))),
                Box::new(simplify(Box::into_inner(second))),
            ),
        },
        other => other,
    }
}

pub trait Visitor {
    fn leaf(&mut self, depth: u32);
    fn branch(&mut self, depth: u32, children: u32);
}

pub fn walk(expression: &Expression, depth: u32, visitor: &mut dyn Visitor) {
    match expression {
        Expression::Number(_) | Expression::Variable(_) => visitor.leaf(depth),
        Expression::Negate(inner) => {
            visitor.branch(depth, 1);
            walk(inner, depth + 1, visitor);
        }
        Expression::Binary(_, left, right) => {
            visitor.branch(depth, 2);
            walk(left, depth + 1, visitor);
            walk(right, depth + 1, visitor);
        }
        Expression::Choose(test, first, second) => {
            visitor.branch(depth, 3);
            walk(test, depth + 1, visitor);
            walk(first, depth + 1, visitor);
            walk(second, depth + 1, visitor);
        }
    }
}

#[derive(Clone, Copy)]
pub struct Counter {
    pub nodes: u64,
    pub deepest: u32,
}

impl Visitor for Counter {
    fn leaf(&mut self, depth: u32) {
        self.nodes += 1;
        if depth > self.deepest {
            self.deepest = depth;
        }
    }

    fn branch(&mut self, _depth: u32, _children: u32) {
        self.nodes += 1;
    }
}
