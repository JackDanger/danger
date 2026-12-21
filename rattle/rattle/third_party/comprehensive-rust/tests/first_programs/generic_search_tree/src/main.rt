// Copyright 2023 Google LLC
// SPDX-License-Identifier: Apache-2.0
// Modified by Anthropic, 2026-12-14

#![dialect(Rust)]

use std::cmp::Ordering;

struct Node<T> {
    value: T,
    left: Tree<T>,
    right: Tree<T>,
}

struct Tree<T> {
    root: Option<Box<Node<T>>>,
}

impl<T: Ord + Clone> Tree<T> {
    fn new() -> Self {
        Tree { root: None }
    }

    fn insert(&mut self, value: T) -> bool {
        match &mut self.root {
            Some(node) => match value.cmp(&node.value) {
                Ordering::Less => node.left.insert(value),
                Ordering::Greater => node.right.insert(value),
                Ordering::Equal => false,
            },
            None => {
                self.root = Some(Box::new(Node {
                    value,
                    left: Tree::new(),
                    right: Tree::new(),
                }));
                true
            }
        }
    }

    fn contains(&self, value: &T) -> bool {
        let mut current = self;
        while let Some(node) = &current.root {
            if *value == node.value {
                return true;
            }
            current = if *value < node.value { &node.left } else { &node.right };
        }
        false
    }

    fn height(&self) -> usize {
        match &self.root {
            Some(node) => 1 + node.left.height().max(node.right.height()),
            None => 0,
        }
    }

    fn in_order(&self) -> Vec<T> {
        let mut values = Vec::new();
        if let Some(node) = &self.root {
            values.extend(node.left.in_order());
            values.push(node.value.clone());
            values.extend(node.right.in_order());
        }
        values
    }
}

fn main() {
    let mut numbers = Tree::new();
    for n in [50, 30, 70, 20, 40, 30, 60, 80, 45] {
        if !numbers.insert(n) {
            println!("{n} is already in the tree");
        }
    }
    println!("Sorted: {:?}", numbers.in_order());
    println!("Height: {}", numbers.height());
    for n in [45, 55] {
        println!("Contains {n}? {}", numbers.contains(&n));
    }

    let mut words = Tree::new();
    for word in "pear fig apple plum fig cherry".split_whitespace() {
        words.insert(word.to_string());
    }
    println!("Words: {}", words.in_order().join(", "));
}
