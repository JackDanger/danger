// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Copy)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shift(u8),
}

#[derive(Clone, Copy)]
enum Never {}

#[derive(Clone, Copy)]
struct Point {
    x: u8,
    y: u8,
    z: u8,
}

fn many(op: &Op) {
    match op {
        Op::Add => {}
    }
}

fn nested(op: Option<Op>) {
    match op {
        None | Some(Op::Add | Op::Sub | Op::Mul | Op::Shift(_)) => {}
    }
}

fn no_arms(op: Option<Op>) {
    match op {}
}

fn beside_an_empty_variant(it: Result<u8, Never>) {
    match it {
        Ok(1) => {}
    }
}

fn fields(point: Point) {
    let _ = Point { y: 1 };
    let Point { mut x, z } = point;
    Point { x } = point;
}

fn counts(op: Op) {
    many(&op, 1);
    Op::Shift();
    if let Op::Shift(_, _) = op {}
}
