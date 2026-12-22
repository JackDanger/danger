// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prints how many calls the pass leaves in each function that it may not decline.

#![targets("x86_64-linux")]
#![total(derives)]

mod build;
mod corpus;

use mir::{Arm, Body, List, PackedFunction, Statement};

#[unconfined]
fn main() {
    report("gcd", &corpus::gcd());
    report("rotate", &corpus::rotate());
    report("factorial", &corpus::factorial());
    report("fibonacci", &corpus::fibonacci());
    report("count_down", &corpus::count_down());
    report("either", &corpus::either());
    report("from_a_loop", &corpus::from_a_loop());
    report("shared", &corpus::shared());
    report("dynamic", &corpus::dynamic());
    report("in_arms", &corpus::in_arms());
    report("length", &corpus::length());
    report("lending", &corpus::lending());
    report("subtracting", &corpus::subtracting());
}

#[unconfined]
fn report(name: &str, function: &PackedFunction) {
    match recursion::recur(build::itself(), &function.get()) {
        Some(new) => println!("{name} leaves {}", calls(new.get().body.clone())),
        None => println!("{name} stays"),
    }
}

fn calls(body: Body<'_>) -> u32 {
    let mut count: u32 = 0;
    for statement in body {
        let inner = match statement {
            Statement::Call(..) => 1,
            Statement::Block(inner)
            | Statement::Loop(inner)
            | Statement::WithStorage(_, _, inner)
            | Statement::WithWitness(_, _, _, _, inner) => calls(inner),
            Statement::Switch(_, arms, otherwise) => calls_in_arms(arms, otherwise),
            Statement::Cond(_, on_true, on_false) => calls(on_true).saturating_add(calls(on_false)),
            _ => 0,
        };
        count = count.saturating_add(inner);
    }
    count
}

fn calls_in_arms<'a>(arms: List<'a, Arm<'a>>, otherwise: Body<'a>) -> u32 {
    let mut count = calls(otherwise);
    for arm in arms {
        count = count.saturating_add(calls(arm.body));
    }
    count
}
