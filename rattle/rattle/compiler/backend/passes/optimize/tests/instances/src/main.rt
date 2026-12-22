// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counts the instances that the optimizer makes. Nested data, long chains of calls and large traits
//! get all of theirs, and polymorphic recursion gets three turns.

mod program;

use mir::GenericArg::Known;
use mir::{FunctionRef, IntTy, List, Rvalue, Statement, Term, TermBuf, Ty};
use program::{Program, id};

const BYTE: Ty = Ty::Int(IntTy::U8);

fn main() {
    for levels in [2, 3, 8, 40] {
        println!("{levels} levels of data: {}", nested(levels).instances());
    }
    println!("a chain of 400: {}", chain(400, None).instances());
    for length in [1, 2, 90, 300] {
        let cycle = chain(length, Some("Left"));
        println!("a growing cycle of {length}: {}", cycle.instances());
    }
    println!("growing two ways: {}", branching().instances());
    println!("growing inside: {}", growing_inside().instances());
    println!("doubling types: {}", doubling(24, false).instances());
    println!("around them, a large callee stays: {}", doubling(24, true).calls_large());
    println!("300 methods: {}", behind_dyn(300, 0).exposed());
    println!("40 supertraits: {}", behind_dyn(1, 40).exposed());
    println!("one hash, two terms: {}", one_hash(0).instances());
    println!("one hash, in doubling terms: {}", one_hash(40).instances());
}

/// `visit` calls its witness's method, which visits the next level. The last is deeper than the others.
fn nested(levels: u32) -> Program {
    let mut program = Program::new();
    let method = FunctionRef::Method(Known(0), id("Trait"), 0, List::empty());
    program.function(
        "visit",
        1,
        &TermBuf::new(),
        &[Statement::Call(0, method, List::empty())],
    );

    for level in 0..levels {
        let mut terms = TermBuf::new();
        terms.push(&Term::Named(id("Left"), List::new(&[0])));
        if level + 1 < levels {
            terms.push(&Term::Impl(id(&format!("impl{}", level + 1)), List::new(&[0])));
        } else {
            terms.push(&Term::Impl(id("last"), List::new(&[1])));
        }
        let method = format!("method{level}");
        program.function(&method, 1, &terms, &[call("visit", &[Known(2)])]);
        program.implementation(&format!("impl{level}"), &[method], &[]);
    }
    program.function("leaf", 1, &TermBuf::new(), &[]);
    program.implementation("last", &[String::from("leaf")], &[]);

    let mut terms = TermBuf::new();
    terms.push(&Term::Type(BYTE));
    terms.push(&Term::Impl(id("impl0"), List::new(&[0])));
    program.function("main", 0, &terms, &[call("visit", &[Known(1)])]);
    program
}

/// Each function calls the next. The last may call the first, with its argument inside this type.
fn chain(length: u32, around: Option<&str>) -> Program {
    let mut program = Program::new();
    for index in 1..length {
        let (own, next) = (format!("link{}", index - 1), format!("link{index}"));
        program.function(&own, 1, &TermBuf::new(), &[call(&next, &[Known(0)])]);
    }
    let (last, mut terms) = (format!("link{}", length.saturating_sub(1)), TermBuf::new());
    match around {
        Some(name) => {
            terms.push(&Term::Named(id(name), List::new(&[0])));
            program.function(&last, 1, &terms, &[call("link0", &[Known(1)])]);
        }
        None => program.function(&last, 1, &terms, &[]),
    }
    start(&mut program, "link0");
    program
}

fn branching() -> Program {
    let (mut program, mut terms) = (Program::new(), TermBuf::new());
    terms.push(&Term::Named(id("Left"), List::new(&[0])));
    terms.push(&Term::Named(id("Right"), List::new(&[0])));
    let calls = [call("grow", &[Known(1)]), call("grow", &[Known(2)])];
    program.function("grow", 1, &terms, &calls);
    start(&mut program, "grow");
    program
}

/// `grow` goes from `Left<T>` to `Left<Right<T>>`, so no argument is a part of the next.
fn growing_inside() -> Program {
    let (mut program, mut terms) = (Program::new(), TermBuf::new());
    terms.push(&Term::Named(id("Left"), List::new(&[0])));
    terms.push(&Term::Impl(id("opens"), List::new(&[0])));
    program.function("wrap", 1, &terms, &[call("grow", &[Known(1), Known(2)])]);

    let method = FunctionRef::Method(Known(1), id("Trait"), 0, List::empty());
    program.function(
        "grow",
        2,
        &TermBuf::new(),
        &[Statement::Call(0, method, List::empty())],
    );

    let mut terms = TermBuf::new();
    terms.push(&Term::Named(id("Right"), List::new(&[0])));
    terms.push(&Term::Named(id("Left"), List::new(&[1])));
    terms.push(&Term::Impl(id("opens"), List::new(&[1])));
    program.function("open", 1, &terms, &[call("grow", &[Known(2), Known(3)])]);
    program.implementation("opens", &[String::from("open")], &[]);
    start(&mut program, "wrap");
    program
}

/// Each level holds the one below twice, at different arguments, and visits both.
fn doubling(levels: u32, recurses: bool) -> Program {
    let mut program = Program::new();
    program.pair("Level0", &TermBuf::new(), [0, 0]);
    let back = [call("main", &[])];
    program.function("visit0", 1, &TermBuf::new(), &back[..recurses as usize]);
    for level in 1..=levels {
        let below = id(&format!("Level{}", level - 1));
        let mut terms = TermBuf::new();
        terms.push(&Term::Named(id("Left"), List::new(&[0])));
        terms.push(&Term::Named(id("Right"), List::new(&[0])));
        terms.push(&Term::Named(below, List::new(&[1])));
        terms.push(&Term::Named(below, List::new(&[2])));
        program.pair(&format!("Level{level}"), &terms, [3, 4]);

        let next = format!("visit{}", level - 1);
        let calls = [call(&next, &[Known(1)]), call(&next, &[Known(2)])];
        program.function(&format!("visit{level}"), 1, &terms, &calls);
    }
    let first = format!("visit{levels}");
    if recurses {
        let mut terms = TermBuf::new();
        terms.push(&Term::Type(BYTE));
        program.add_large();
        program.function(
            "main",
            0,
            &terms,
            &[call("large", &[]), call(&first, &[Known(0)])],
        );
    } else {
        start(&mut program, &first);
    }
    program
}

/// Only a table leads to the methods. Each supertrait has one.
fn behind_dyn(methods: u32, supertraits: u32) -> Program {
    let (mut program, mut own, mut parts) = (Program::new(), Vec::new(), Vec::new());
    for index in 0..methods {
        let method = format!("method{index}");
        program.function(&method, 1, &TermBuf::new(), &[]);
        own.push(method);
    }
    for index in 0..supertraits {
        let (method, part) = (format!("inherited{index}"), format!("part{index}"));
        program.function(&method, 1, &TermBuf::new(), &[]);
        program.implementation(&part, &[method], &[]);
        parts.push(part);
    }
    program.implementation("whole", &own, &parts);

    let mut terms = TermBuf::new();
    terms.push(&Term::Type(BYTE));
    terms.push(&Term::Impl(id("whole"), List::new(&[0])));
    program.function(
        "main",
        0,
        &terms,
        &[Statement::Assign(1, Rvalue::TablePointer(1))],
    );
    program
}

/// The number's term has the hash of `u8`'s. Each level holds the one below twice.
fn one_hash(levels: u32) -> Program {
    let (mut program, mut terms) = (Program::new(), TermBuf::new());
    program.function("of_type", 1, &TermBuf::new(), &[]);
    program.function("of_number", 1, &TermBuf::new(), &[]);
    let mut of_type = terms.push(&Term::Type(BYTE));
    let mut of_number = terms.push(&Term::Const(9196711142784896115));
    for _level in 0..levels {
        of_type = terms.push(&Term::Named(id("Both"), List::new(&[of_type, of_type])));
        of_number = terms.push(&Term::Named(id("Both"), List::new(&[of_number, of_number])));
    }
    let (of_type, of_number) = ([Known(of_type)], [Known(of_number)]);
    let calls = [call("of_type", &of_type), call("of_number", &of_number)];
    program.function("main", 0, &terms, &calls);
    program
}

fn start(program: &mut Program, first: &str) {
    let mut terms = TermBuf::new();
    terms.push(&Term::Type(BYTE));
    program.function("main", 0, &terms, &[call(first, &[Known(0)])]);
}

fn call<'a>(callee: &str, arguments: &'a [mir::GenericArg]) -> Statement<'a> {
    let name = FunctionRef::Function(id(callee), List::new(arguments));
    Statement::Call(0, name, List::empty())
}
