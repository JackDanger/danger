// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads postfix notation.

use core::str;
use exprc::expr::{BinOp, Expr, UnOp, free};

pub fn parse(mut text: &[u8]) -> Option<Expr> {
    let mut stack = Vec::new();
    let mut word = Vec::new();
    let mut fine = true;
    while let [byte, rest @ ..] = text {
        if !is_space(*byte) {
            word.push(*byte);
        }
        if word.len() > 0 && (is_space(*byte) || rest.len() == 0) {
            fine = fine && read_word(&mut stack, &word);
            word = Vec::new();
        }
        text = rest;
    }

    let whole = if fine && stack.len() == 1 {
        stack.pop()
    } else {
        None
    };
    free(stack);
    whole
}

/// Returns false if the word is unknown or lacks operands.
fn read_word(stack: &mut Vec<Expr>, word: &[u8]) -> bool {
    if let Some(op) = unary_op(word) {
        if stack.len() < 1 {
            return false;
        }
        let operand = pop(stack);
        stack.push(Expr::Un(op, operand));
    } else if let Some(op) = binary_op(word) {
        if stack.len() < 2 {
            return false;
        }
        let right = pop(stack);
        let left = pop(stack);
        stack.push(Expr::Bin(op, left, right));
    } else if let Some(n) = number(word) {
        stack.push(Expr::Const(n));
    } else {
        return false;
    }
    true
}

fn pop(stack: &mut Vec<Expr>) -> Box<Expr> {
    Box::new(stack.pop().unwrap())
}

fn unary_op(word: &[u8]) -> Option<UnOp> {
    match word {
        b"neg" => Some(UnOp::Neg),
        b"not" => Some(UnOp::Not),
        _ => None,
    }
}

fn binary_op(word: &[u8]) -> Option<BinOp> {
    match word {
        b"add" => Some(BinOp::Add),
        b"sub" => Some(BinOp::Sub),
        b"mul" => Some(BinOp::Mul),
        b"and" => Some(BinOp::And),
        b"or" => Some(BinOp::Or),
        b"xor" => Some(BinOp::Xor),
        _ => None,
    }
}

fn number(word: &[u8]) -> Option<i64> {
    str::from_utf8(word).ok()?.parse::<i64>().ok()
}

fn is_space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'\r')
}
