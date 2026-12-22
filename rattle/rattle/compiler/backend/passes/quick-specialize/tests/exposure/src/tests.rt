// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::program::{Program, Step, id};
use base::ItemId;
use mir::{IntTy, List, Term, Ty};
use specializer::DEFAULT_FUEL;

const BYTE: Ty = Ty::Int(IntTy::U8);

fn pair(arguments: &[u32]) -> Term<'_> {
    Term::Named(id("Pair", 0), List::new(arguments))
}

fn witness(own: ItemId, arguments: &[u32]) -> Term<'_> {
    Term::Impl(own, List::new(arguments))
}

fn make_table(program: &mut Program, first: ItemId) {
    let terms = [Term::Type(BYTE), witness(first, &[0])];
    program.function(id("main", 0), 0, &terms, &[Step::MakeTable(1)]);
}

/// `main` points to functions with this much work each. It has about 1,100 instructions to spend.
fn pointers(sizes: &[u32]) -> usize {
    let (mut program, mut steps) = (Program::new(), Vec::new());
    for (index, size) in sizes.iter().enumerate() {
        let (entry, rest) = (id("entry", index as u64), id("rest", index as u64));
        program.function(entry, size / 2, &[], &[Step::Call(rest, 0)]);
        program.function(rest, size / 2, &[], &[]);
        steps.push(Step::PointTo(entry, 0));
    }
    program.function(id("main", 0), 0, &[Term::Type(BYTE)], &steps);
    program.bought(16)
}

#[test]
fn a_large_callee_gets_what_the_others_leave() {
    assert_eq!(pointers(&[800]), 1);
    assert_eq!(pointers(&[800, 20, 20]), 3);
    assert_eq!(pointers(&[2000]), 0);
}

#[test]
fn a_callee_that_is_too_large_costs_the_others_little() {
    assert_eq!(pointers(&[900, 900, 900, 900, 300]), 1);
}

#[test]
fn supertraits_are_followed_to_their_end() {
    let mut program = Program::new();
    for level in 0..12u64 {
        let (own, method) = (id("impl", level), id("method", level));
        program.function(method, 1, &[], &[]);
        let next = witness(id("impl", (level + 1).min(11)), &[0]);
        program.implement(own, method, &[next], &[0, 1]);
    }
    make_table(&mut program, id("impl", 0));
    assert_eq!(program.bought(DEFAULT_FUEL), 12);
}

#[test]
fn parts_that_grow_have_an_end() {
    let mut program = Program::new();
    let (own, method) = (id("impl", 0), id("method", 0));
    program.function(method, 1, &[], &[]);
    let terms = [pair(&[0, 0]), witness(own, &[1])];
    program.implement(own, method, &terms, &[0, 2]);
    make_table(&mut program, own);
    assert_eq!(program.bought(DEFAULT_FUEL), 5);
}

#[test]
fn a_method_may_expose_itself_twice_at_larger_types() {
    let mut program = Program::new();
    let (own, method) = (id("impl", 0), id("method", 0));
    let terms = [pair(&[0, 0]), witness(own, &[1])];
    program.function(method, 1, &terms, &[Step::MakeTable(2)]);
    program.implement(own, method, &[], &[0]);
    make_table(&mut program, own);
    assert_eq!(program.bought(DEFAULT_FUEL), 3);
}

/// A pointer to a function at a balanced tree of pairs, whose leaves are arrays of different lengths.
fn wide_type(leaves: u32) -> usize {
    let mut links = Vec::new();
    'links: for index in 1..leaves {
        let left = index.wrapping_sub(1).wrapping_mul(2);
        links.push([left, left.wrapping_add(1)]);
    }
    let mut terms = Vec::new();
    'leaves: for index in 0..leaves {
        terms.push(Term::FixedArray(BYTE, index as u64));
    }
    'pairs: for link in &links {
        terms.push(pair(link));
    }
    let (mut program, root) = (Program::new(), leaves.wrapping_mul(2).wrapping_sub(2));
    program.function(id("callee", 0), 1, &[], &[]);
    let steps = [Step::PointTo(id("callee", 0), root)];
    program.function(id("main", 0), 0, &terms, &steps);
    program.bought(DEFAULT_FUEL)
}

#[test]
fn the_terms_of_a_copy_are_paid_for() {
    assert_eq!(wide_type(256), 1);
    assert_eq!(wide_type(1024), 0);
}

/// A pointer to a function at a struct with this many fields.
fn long_type(fields: usize) -> usize {
    let mut program = Program::new();
    program.record(id("Record", 0), &vec![BYTE; fields]);
    program.function(id("callee", 0), 1, &[], &[]);
    let terms = [Term::Named(id("Record", 0), List::empty())];
    let steps = [Step::PointTo(id("callee", 0), 0)];
    program.function(id("main", 0), 0, &terms, &steps);
    program.bought(DEFAULT_FUEL)
}

#[test]
fn the_fields_of_a_copy_are_paid_for() {
    assert_eq!(long_type(4096), 1);
    assert_eq!(long_type(32768), 0);
}

/// `main` calls a copy, which makes a `dyn` further down if its guard holds.
fn guarded(holds: bool) -> usize {
    let mut program = Program::new();
    let (own, method) = (id("impl", 0), id("method", 0));
    program.guard(holds);
    program.function(method, 1, &[], &[]);
    program.implement(own, method, &[], &[0]);
    let (outer, inner) = (id("outer", 0), id("inner", 0));
    program.function(inner, 1, &[witness(own, &[0])], &[Step::MakeTable(1)]);
    program.function(outer, 0, &[], &[Step::CallGuarded(inner, 0)]);
    let steps = [Step::Call(outer, 0)];
    program.function(id("main", 0), 0, &[Term::Type(BYTE)], &steps);
    program.bought(DEFAULT_FUEL)
}

#[test]
fn nothing_is_bought_behind_a_guard_that_fails() {
    assert_eq!(guarded(true), 1);
    assert_eq!(guarded(false), 0);
}

fn provided(receiver: Ty) -> usize {
    let mut program = Program::new();
    let (own, method) = (id("impl", 0), id("method", 0));
    program.provide(method, &[pair(&[0, 0])], receiver);
    program.implement_by_default(own, method);
    make_table(&mut program, own);
    program.bought(DEFAULT_FUEL)
}

#[test]
fn only_a_provided_method_that_takes_self_by_value_is_passed_over() {
    assert_eq!(provided(Ty::Term(0)), 0);
    assert_eq!(provided(Ty::Term(2)), 1);
}
