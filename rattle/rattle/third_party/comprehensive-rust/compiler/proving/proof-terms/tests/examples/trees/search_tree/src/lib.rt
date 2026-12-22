// Copyright 2023 Google LLC
// SPDX-License-Identifier: Apache-2.0
// Modified by Anthropic, 2026-12-14

//! Types that recur through an `Option` and through each other. They have no model, and need no proofs.

#[derive(Drop)]
struct Node<V> {
    key: u8,
    value: V,
    left: Tree<V>,
    right: Tree<V>,
}

#[derive(Drop)]
struct Tree<V>(Option<Box<Node<V>>>);

impl<V: Drop> Tree<V> {
    fn insert(&mut self, key: u8, value: V) {
        match &mut self.0 {
            None => {
                self.0 = Some(Box::new(Node { key, value, left: Tree(None), right: Tree(None) }))
            }
            Some(node) => {
                if key < node.key {
                    node.left.insert(key, value)
                } else if key > node.key {
                    node.right.insert(key, value)
                } else {
                    node.value = value
                }
            }
        }
    }

    fn get(&self, key: u8) -> Option<&V> {
        let Some(node) = &self.0 else {
            return None;
        };
        if key == node.key {
            Some(&node.value)
        } else if key < node.key {
            node.left.get(key)
        } else {
            node.right.get(key)
        }
    }
}

#[derive(Drop)]
struct Link {
    next: Option<Box<Link>>,
}

fn grow(rest: Link) -> Link {
    Link { next: Some(Box::new(rest)) }
}

pub fn finds(key: u8) -> bool {
    let mut tree = Tree(None);
    tree.insert(1, true);
    tree.insert(2, false);
    tree.get(key).is_some()
}
