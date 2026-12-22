// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cmp::Ordering;

struct Node<T> {
    value: T,
    left: Option<Box<Node<T>>>,
    right: Option<Box<Node<T>>>,
}

struct Tree<T> {
    root: Option<Box<Node<T>>>,
    len: usize,
}

impl<T> Node<T> {
    fn height(&self) -> usize {
        let left = self.left.as_ref().map_or(0, |n| n.height());
        let right = self.right.as_ref().map_or(0, |n| n.height());
        1 + left.max(right)
    }

    fn walk<'a>(&'a self, out: &mut Vec<&'a T>) {
        if let Some(left) = &self.left {
            left.walk(out);
        }
        out.push(&self.value);
        if let Some(right) = &self.right {
            right.walk(out);
        }
    }
}

impl<T: Ord> Tree<T> {
    fn new() -> Self {
        Tree { root: None, len: 0 }
    }

    fn insert(&mut self, value: T) -> bool {
        let mut slot = &mut self.root;
        while let Some(node) = slot {
            match value.cmp(&node.value) {
                Ordering::Less => slot = &mut node.left,
                Ordering::Greater => slot = &mut node.right,
                Ordering::Equal => return false,
            }
        }
        *slot = Some(Box::new(Node { value, left: None, right: None }));
        self.len += 1;
        true
    }

    fn contains(&self, value: &T) -> bool {
        let mut current = &self.root;
        while let Some(node) = current {
            current = match value.cmp(&node.value) {
                Ordering::Less => &node.left,
                Ordering::Greater => &node.right,
                Ordering::Equal => return true,
            };
        }
        false
    }

    fn height(&self) -> usize {
        self.root.as_ref().map_or(0, |n| n.height())
    }

    fn sorted(&self) -> Vec<&T> {
        let mut out = Vec::with_capacity(self.len);
        if let Some(root) = &self.root {
            root.walk(&mut out);
        }
        out
    }
}

fn main() {
    let mut numbers = Tree::new();
    for n in [41, 17, 68, 5, 23, 17, 90, 54, 29] {
        if !numbers.insert(n) {
            println!("{n} is already in the tree");
        }
    }
    assert_eq!(numbers.len, 8);
    println!("{:?} (height {})", numbers.sorted(), numbers.height());
    println!("has 23: {}, has 24: {}", numbers.contains(&23), numbers.contains(&24));

    let mut birds = Tree::new();
    for bird in "wren heron swift avocet kite".split(' ') {
        birds.insert(String::from(bird));
    }
    println!("{:?} (height {})", birds.sorted(), birds.height());
    println!("first: {:?}", birds.sorted().first());
}
