// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A nested pattern uses up a linear enum inside another.

enum Expr {
    Const(u8),
    Zero,
}

enum Task {
    Visit(Expr),
    Both(Expr, Expr),
    Done,
}

fn value(expr: Expr) -> u8 {
    match expr {
        Expr::Const(n) => n,
        Expr::Zero => 0,
    }
}

fn first(task: Task) -> u8 {
    match task {
        Task::Visit(Expr::Const(n)) => n,
        Task::Visit(Expr::Zero) => 0,
        Task::Both(Expr::Const(n), other) => n | value(other),
        Task::Both(Expr::Zero, other) => value(other),
        Task::Done => 0,
    }
}

fn unless_done(task: Task) -> u8 {
    match task {
        Task::Done => 1,
        other => first(other),
    }
}

fn main() -> u8 {
    unless_done(Task::Visit(Expr::Const(0)))
}
