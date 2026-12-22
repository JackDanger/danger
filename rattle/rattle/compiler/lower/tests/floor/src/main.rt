// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bodies that lowering must accept, and one that it must refuse. It prints the MIR of each.

#![targets("x86_64-linux")]
#![total(derives)]

mod bodies;
mod families;
mod library;
mod sketch;

use base::ItemId;
use known::{Listing, Marks, Source, admit_item, admit_unproved};
use lower::{Context, Error, Lowered, Scratch};
use mir::{Body, Statement};
use types::{Item, Items, Tested};

#[unconfined]
fn main() {
    let items = library::items();
    let mut scratch = Scratch::new();

    for (name, function) in &bodies::functions() {
        let mut out = Lowered::new();
        lower(&items, Source::Function(function), &mut scratch, &mut out).expect("the body lowers");
        print_all(name, &out);
        println!("must move {:?}", function.must_move());
    }

    for (name, coroutine) in &[
        ("coroutine", bodies::coroutine(false)),
        ("linear coroutine", bodies::coroutine(true)),
        ("family coroutine", families::coroutine()),
    ] {
        let mut out = Lowered::new();
        lower(&items, Source::Coroutine(coroutine), &mut scratch, &mut out).expect(
            "the coroutine lowers",
        );
        print_all(name, &out);
    }

    let (function, mut out) = (bodies::pointer_to_intrinsic(), Lowered::new());
    let refused = lower(&items, Source::Function(&function), &mut scratch, &mut out);
    println!("== pointer to an intrinsic");
    println!("{refused:?}");

    let mut tested = Tested::new(&items);
    let (mut marks, mut out) = (tested.marks(), Lowered::new());
    let declared = admit_item(&mut tested, &mut marks, library::id("exported")).expect(
        "the function is admitted",
    );
    let crosses = Context::item(declared, &mut scratch, &mut out);
    println!("== function that C may call");
    let (defined, declared) = (out.functions().len(), out.declarations().len());
    println!("{crosses:?} {defined} {declared}");
}

fn lower(
    items: &Items,
    source: Source<'_>,
    scratch: &mut Scratch,
    out: &mut Lowered,
) -> Result<(), Error> {
    let mut tested = Tested::new(items);
    let (mut marks, mut listing, local) = (tested.marks(), Listing::new(), Vec::new());
    match admit(&mut tested, &mut marks, &mut listing, &local, source) {
        (id, known::Body::Function(it)) => Context::function(it, id, scratch, out),
        (id, known::Body::Coroutine(it)) => Context::coroutine(it, id, out),
    }
}

fn admit<'a, 't: 'a>(
    tested: &mut Tested<'t>,
    marks: &'a mut Marks,
    listing: &'a mut Listing,
    local: &'a [Item],
    source: Source<'a>,
) -> (ItemId, known::Body<'a>) {
    let sources = [(ItemId::root("floor"), source)];
    let admission = admit_unproved(tested, marks, listing, local, &sources).expect(
        "the body is admitted",
    );
    let bodies = admission.bodies.as_slice();
    assert!(bodies.len() == 1);
    let (id, body) = bodies[0];
    (id, body)
}

#[unconfined]
fn print_all(name: &str, out: &Lowered) {
    println!("== {name}");
    for made in out.declarations() {
        println!("{:?}", made.1.get());
    }
    for made in out.functions() {
        let function = made.1.get();
        println!("{:?} {:?}", made.0, function);
        print_body(function.body, 1);
    }
}

#[unconfined]
fn print_body(body: Body<'_>, depth: usize) {
    let inner = depth.saturating_add(1);
    for statement in body {
        println!("{}{:?}", "  ".repeat(depth), statement);
        match statement {
            Statement::WithStorage(_, _, it) | Statement::Block(it) | Statement::Loop(it) => {
                print_body(it, inner);
            }
            Statement::Cond(_, first, second) => {
                print_body(first, inner);
                println!("{}else", "  ".repeat(depth));
                print_body(second, inner);
            }
            Statement::Switch(_, arms, last) => {
                for arm in arms {
                    print_body(arm.body, inner);
                    println!("{}or", "  ".repeat(depth));
                }
                print_body(last, inner);
            }
            _ => {}
        }
    }
}
