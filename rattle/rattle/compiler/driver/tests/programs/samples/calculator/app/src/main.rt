// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs each line of its input. `@name = ..` sets a variable, and any other line prints a value.

use library::{
    Counter, Expression, Fault, Line, List, Names, Output, Parser, Visitor, compile, mix, read_all, run,
    simplify, walk,
};

/// Sums the shape of a tree.
#[derive(Clone, Copy)]
struct Shape(u64);

impl Visitor for Shape {
    fn leaf(&mut self, depth: u32) {
        self.0 = mix(self.0 ^ depth as u64);
    }

    fn branch(&mut self, depth: u32, children: u32) {
        self.0 = mix(self.0.wrapping_add((depth * 4 + children) as u64));
    }
}

fn evaluate(expression: &Expression, variables: &List<Option<i64>>) -> Result<i64, Fault> {
    let mut code = List::new();
    compile(expression, &mut code);
    run(&code, variables)
}

fn print(result: Result<i64, Fault>, output: &mut Output) {
    match result {
        Ok(value) => {
            output.signed(value);
            output.byte(b'\n');
        }
        Err(Fault::Division) => output.line(b'd', 0),
        Err(Fault::Unset(number)) => output.line(b'u', number as u64),
        Err(Fault::Empty) => output.line(b'e', 0),
    }
}

fn main() -> u8 {
    let text = read_all();
    let mut names = Names::new();
    let mut lines = List::new();
    let mut parser = Parser::new(text.as_slice(), &mut names);
    while !parser.is_done() {
        lines.push(parser.line());
    }
    drop(parser);

    let mut variables = List::filled(None, names.len());
    let mut output = Output::new();
    let (mut before, mut after) = (Counter { nodes: 0, deepest: 0 }, Counter { nodes: 0, deepest: 0 });
    let mut shape = Shape(1);
    let mut wrong = 0;
    let mut index = 0;
    while index < lines.len() {
        match lines.at_mut(index).take() {
            Some(Line::Assign(target, expression)) => match evaluate(&expression, &variables) {
                Ok(value) => variables.set(target as usize, Some(value)),
                fault => print(fault, &mut output),
            },
            Some(Line::Print(expression)) => {
                walk(&expression, 0, &mut before);
                let simple = simplify(expression);
                walk(&simple, 0, &mut after);
                walk(&simple, 0, &mut shape);
                print(evaluate(&simple, &variables), &mut output);
            }
            None => wrong += 1,
        }
        index += 1;
    }
    output.line(b'n', before.nodes);
    output.line(b'm', after.nodes);
    output.line(b'h', (100 * before.deepest + after.deepest) as u64);
    output.line(b's', shape.0);
    if output.finish() { wrong } else { 255 }
}
