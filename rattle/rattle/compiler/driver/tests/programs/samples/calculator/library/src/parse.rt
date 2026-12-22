// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::{Expression, Line, Operator};
use collections::{List, Map};

#[derive(Drop)]
pub struct Names {
    numbers: Map<List<u8>, u32>,
}

impl Names {
    pub fn new() -> Names {
        Names { numbers: Map::new() }
    }

    pub fn len(&self) -> usize {
        self.numbers.len()
    }

    fn number(&mut self, name: List<u8>) -> u32 {
        if let Some(number) = self.numbers.get(&name) {
            return *number;
        }
        let number = self.numbers.len() as u32;
        self.numbers.insert(name, number);
        number
    }
}

#[derive(Drop)]
pub struct Parser<'a> {
    text: &'a [u8],
    at: usize,
    names: &'a mut Names,
}

fn is_letter(byte: u8) -> bool {
    byte >= b'a' && byte <= b'z'
}

fn is_digit(byte: u8) -> bool {
    byte >= b'0' && byte <= b'9'
}

impl<'a> Parser<'a> {
    pub fn new(text: &'a [u8], names: &'a mut Names) -> Parser<'a> {
        Parser { text, at: 0, names }
    }

    pub fn is_done(&self) -> bool {
        self.at >= self.text.len()
    }

    /// The end of the text reads as the end of a line.
    fn here(&self) -> u8 {
        if self.is_done() { b'\n' } else { self.text[self.at] }
    }

    fn peek(&mut self) -> u8 {
        while self.here() == b' ' {
            self.at += 1;
        }
        self.here()
    }

    fn take(&mut self, byte: u8) -> bool {
        let found = self.peek() == byte;
        if found {
            self.at += 1;
        }
        found
    }

    fn expect(&mut self, byte: u8) -> Option<()> {
        if self.take(byte) { Some(()) } else { None }
    }

    fn name(&mut self) -> u32 {
        let mut name = List::new();
        while is_letter(self.here()) {
            name.push(self.here());
            self.at += 1;
        }
        self.names.number(name)
    }

    fn atom(&mut self) -> Option<Expression> {
        let first = self.peek();
        if is_digit(first) {
            let mut value = 0;
            while is_digit(self.here()) {
                value = 10 * value + (self.here() - b'0') as i64;
                self.at += 1;
            }
            return Some(Expression::Number(value));
        }
        if is_letter(first) {
            return Some(Expression::Variable(self.name()));
        }
        if self.take(b'-') {
            return Some(Expression::Negate(Box::new(self.atom()?)));
        }
        self.expect(b'(')?;
        let inner = self.choice()?;
        self.expect(b')')?;
        Some(inner)
    }

    fn product(&mut self) -> Option<Expression> {
        let mut left = self.atom()?;
        loop {
            let operator = match self.peek() {
                b'*' => Operator::Multiply,
                b'/' => Operator::Divide,
                b'%' => Operator::Remainder,
                _ => return Some(left),
            };
            self.at += 1;
            let right = self.atom()?;
            left = Expression::Binary(operator, Box::new(left), Box::new(right));
        }
    }

    fn sum(&mut self) -> Option<Expression> {
        let mut left = self.product()?;
        loop {
            let operator = match self.peek() {
                b'+' => Operator::Add,
                b'-' => Operator::Subtract,
                _ => return Some(left),
            };
            self.at += 1;
            let right = self.product()?;
            left = Expression::Binary(operator, Box::new(left), Box::new(right));
        }
    }

    fn comparison(&mut self) -> Option<Expression> {
        let left = self.sum()?;
        if !self.take(b'<') {
            return Some(left);
        }
        let right = self.sum()?;
        Some(Expression::Binary(Operator::Less, Box::new(left), Box::new(right)))
    }

    fn choice(&mut self) -> Option<Expression> {
        let test = self.comparison()?;
        if !self.take(b'?') {
            return Some(test);
        }
        let first = self.choice()?;
        self.expect(b':')?;
        let second = self.choice()?;
        Some(Expression::Choose(Box::new(test), Box::new(first), Box::new(second)))
    }

    fn statement(&mut self) -> Option<Line> {
        let line = if self.take(b'@') {
            let target = self.name();
            self.expect(b'=')?;
            Line::Assign(target, self.choice()?)
        } else {
            Line::Print(self.choice()?)
        };
        if self.peek() == b'\n' { Some(line) } else { None }
    }

    /// Goes on to the next line, whether or not this one is right.
    pub fn line(&mut self) -> Option<Line> {
        let line = self.statement();
        while self.here() != b'\n' {
            self.at += 1;
        }
        self.at += 1;
        line
    }
}
