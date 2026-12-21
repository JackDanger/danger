// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moving fields out of a box. Each value prints its number when it is dropped.

#![dialect(Rust)]

struct Noisy(u8);

impl Drop for Noisy {
    fn drop(&mut self) {
        print!("{} ", self.0);
    }
}

struct Three {
    first: Noisy,
    second: Noisy,
    third: Noisy,
    count: u8,
}

fn three() -> Box<Three> {
    Box::new(Three { first: Noisy(1), second: Noisy(2), third: Noisy(3), count: 7 })
}

struct Node {
    value: String,
    next: Option<Box<Node>>,
}

fn pop(head: &mut Option<Box<Node>>) -> Option<String> {
    head.take().map(|node| {
        *head = node.next;
        node.value
    })
}

fn leaves_the_rest() {
    let _earlier = Noisy(8);
    let boxed = three();
    let _later = Noisy(9);
    drop(boxed.second);
    print!("count {} ", boxed.count);
}

fn on_one_branch(boxed: Box<Three>, moves: bool) -> Option<Box<Three>> {
    if moves {
        drop(boxed.third);
        drop(boxed.first);
        return None;
    }
    Some(boxed)
}

fn refills_a_field(mut boxed: Box<Three>) {
    let _first = boxed.first;
    for number in 4..7 {
        boxed.first = Noisy(number);
        boxed.count += number;
    }
    print!("count {} ", boxed.count);
}

fn updates(boxed: Box<Three>) -> Three {
    Three { second: Noisy(5), ..*boxed }
}

/// Its argument isn't the closure in the box, and so has a signature of its own.
fn shown<T: std::fmt::Display + 'static>(make: impl Fn() -> T + 'static) -> Box<dyn Fn() -> u8> {
    print!("{} ", make());
    Box::new(|| !0)
}

fn main() {
    let mut head = None;
    for value in ["one", "two"] {
        head = Some(Box::new(Node { value: value.to_string(), next: head }));
    }
    println!("{:?} {:?} {:?}", pop(&mut head), pop(&mut head), pop(&mut head));

    leaves_the_rest();
    println!("rest");
    on_one_branch(three(), true);
    on_one_branch(three(), false);
    println!("branches");
    refills_a_field(three());
    println!("refilled");
    updates(three());
    println!("updated");

    let mut boxed = Box::new(Some(1));
    *boxed.as_mut() = Some(2);
    let inside: &Option<u8> = boxed.as_ref();
    println!("{inside:?}");

    let byte: Box<dyn Fn() -> u8> = shown(|| !0);
    println!("{}", byte());
}
