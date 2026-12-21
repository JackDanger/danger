// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

struct Loud(u32);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

#[derive(Debug)]
enum List {
    Empty,
    Link(u32, Rc<List>),
}

struct Node {
    value: u32,
    children: Vec<Rc<RefCell<Node>>>,
}

fn total(node: &Rc<RefCell<Node>>) -> u32 {
    let node = node.borrow();
    let mut sum = node.value;
    for child in node.children.iter() {
        sum += total(child);
    }
    sum
}

fn main() {
    let first = Rc::new(Loud(1));
    let second = Rc::clone(&first);
    println!("{}", Rc::ptr_eq(&first, &second));
    drop(first);
    println!("one owner is left");
    drop(second);

    let tail = Rc::new(List::Link(2, Rc::new(List::Empty)));
    println!("{:?} {:?}", List::Link(0, tail.clone()), List::Link(1, tail));

    let leaf = Rc::new(RefCell::new(Node { value: 1, children: Vec::new() }));
    let root = Rc::new(RefCell::new(Node { value: 10, children: vec![leaf.clone(), leaf.clone()] }));
    leaf.borrow_mut().value = 5;
    println!("{}", total(&root));

    let mut text = Rc::new(String::from("a"));
    let before = text.clone();
    Rc::make_mut(&mut text).push('b');
    println!("{before} {text} {} {:?}", before < text, Rc::into_inner(text.clone()));

    let mut counts: HashMap<Rc<String>, Rc<Cell<u32>>> = HashMap::new();
    counts.insert(before.clone(), Rc::default());
    counts[&before].set(3);
    println!("{counts:?}");
}
