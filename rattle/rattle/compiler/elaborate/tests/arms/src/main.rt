// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arms that share a switch are chosen, and their guards run, as if each were tried in turn.

#![dialect(Rust)]

enum Token {
    Number(u8),
    Letter(u8),
    Pair(bool, u8),
    End,
}

fn ask(name: &str, answer: bool) -> bool {
    print!("{name}? ");
    answer
}

fn ranges(n: u8) -> u8 {
    match n {
        0 => 0,
        2..=4 => 1,
        1 | 5 => 2,
        4 | 6 => 3,
        5 | 7 => 4,
        _ => 5,
    }
}

fn guards(n: u8, holds: bool) -> u8 {
    match n {
        0 if holds => 0,
        1 => 1,
        0 | 2 if ask("even", holds) => 2,
        3 => 3,
        _ if ask("any", false) => 4,
        2 => 5,
        4 if ask("four", !holds) => 6,
        _ => 7,
    }
}

fn nested(token: &Token) -> u8 {
    match token {
        Token::Number(0) => 0,
        Token::Pair(false, 0) => 1,
        Token::Number(1 | 2) => 2,
        Token::Pair(true, 0) => 3,
        Token::Pair(false, 1) => 4,
        Token::Pair(true, 1) => 5,
        Token::Number(n) | Token::Letter(n) => *n,
        _ => 9,
    }
}

fn main() {
    for n in 0..9 {
        println!("{} {} {}", ranges(n), guards(n, false), guards(n, true));
    }
    for n in 0..4 {
        let (number, letter) = (nested(&Token::Number(n)), nested(&Token::Letter(n)));
        let (off, on) = (nested(&Token::Pair(false, n)), nested(&Token::Pair(true, n)));
        println!("{number} {letter} {off} {on}");
    }
    println!("{}", nested(&Token::End));
}
