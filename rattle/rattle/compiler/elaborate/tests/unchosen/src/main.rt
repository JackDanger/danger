// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An arm that the arms above it cover never runs, and changes nothing for the others.

#![dialect(Rust)]

enum Token {
    End,
    Number(u8),
    Word(String),
}

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        print!("drop {} ", self.0);
    }
}

fn ask(answer: bool) -> bool {
    print!("ask ");
    answer
}

fn after_a_guard(token: &mut Token, holds: bool) -> u8 {
    match token {
        Token::End => 0,
        _ if ask(holds) => 1,
        Token::Number(_) => 2,
        Token::Word(_) => 3,
        Token::End => 4,
    }
}

fn moving(token: Token, holds: bool) -> usize {
    match token {
        Token::Word(word) => word.len(),
        _ if ask(holds) => 10,
        Token::End | Token::Number(_) => 11,
        Token::Word(word) => word.len() + 20,
    }
}

fn in_a_pair(flag: bool, number: Option<u8>) -> u8 {
    match (flag, number) {
        (true, _) => 0,
        (false, Some(number)) => number,
        (true, None) => 1,
        (false, None) => 2,
    }
}

fn dropping(value: Option<Loud>, other: Loud) -> u8 {
    match value {
        Some(_) => 0,
        None if ask(other.0 == 3) => 1,
        None => 2,
        Some(inner) => {
            drop(other);
            inner.0
        }
    }
}

fn in_a_slice(bytes: &[u8]) -> u8 {
    match bytes {
        [] => 0,
        [only] => *only,
        [first, second, ..] => first ^ second,
        [only] => *only ^ 1,
    }
}

fn main() {
    for holds in [false, true] {
        for mut token in [
            Token::End,
            Token::Number(7),
            Token::Word("four".to_string()),
        ] {
            println!("{}", after_a_guard(&mut token, holds));
            println!("{}", moving(token, holds));
        }
    }
    println!("{} {}", in_a_pair(true, None), in_a_pair(false, Some(5)));
    println!("{}", dropping(Some(Loud(1)), Loud(2)));
    println!("{}", dropping(None, Loud(3)));
    println!("{}", dropping(None, Loud(4)));
    println!("{} {} {}", in_a_slice(&[]), in_a_slice(&[6]), in_a_slice(&[3, 5]));
}
