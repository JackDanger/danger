// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

#[derive(Debug, Clone, Copy, PartialEq)]
enum Token {
    Number(i64),
    Plus,
    Minus,
    Times,
    Divide,
}

fn tokenize(input: &str) -> Result<Vec<Token>, String> {
    input
        .split_whitespace()
        .map(|word| match word {
            "+" => Ok(Token::Plus),
            "-" => Ok(Token::Minus),
            "*" => Ok(Token::Times),
            "/" => Ok(Token::Divide),
            _ => word
                .parse()
                .map(Token::Number)
                .map_err(|e| format!("bad token '{word}': {e}")),
        })
        .collect()
}

fn evaluate(tokens: &[Token]) -> Result<i64, String> {
    let mut stack = Vec::new();
    for &token in tokens {
        if let Token::Number(n) = token {
            stack.push(n);
            continue;
        }
        let (Some(right), Some(left)) = (stack.pop(), stack.pop()) else {
            return Err(format!("not enough operands for {token:?}"));
        };
        let value = match token {
            Token::Plus => left + right,
            Token::Minus => left - right,
            Token::Times => left * right,
            Token::Divide if right == 0 => return Err("division by zero".into()),
            Token::Divide => left / right,
            Token::Number(_) => unreachable!(),
        };
        stack.push(value);
    }
    match stack.as_slice() {
        [result] => Ok(*result),
        [] => Err("empty expression".to_string()),
        rest => Err(format!("leftover values: {rest:?}")),
    }
}

fn main() {
    let inputs = ["3 4 +", "12 2 5 * - 7 *", "-9 2 /", "1 0 /", "8 +", "2 two *", "1 2 3 +", ""];
    for input in inputs {
        match tokenize(input).and_then(|tokens| evaluate(&tokens)) {
            Ok(value) => println!("{input:?} = {value}"),
            Err(message) => println!("{input:?} failed: {message}"),
        }
    }
}
