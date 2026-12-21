// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use collections::Order;

#[derive(Drop)]
struct Node<K, V> {
    key: K,
    value: V,
    height: u32,
    left: Tree<K, V>,
    right: Tree<K, V>,
}

/// A balanced search tree.
#[derive(Drop)]
pub struct Tree<K, V>(Option<Box<Node<K, V>>>);

impl<K: Order + Drop, V: Drop> Tree<K, V> {
    pub fn new() -> Tree<K, V> {
        Tree(None)
    }

    pub fn height(&self) -> u32 {
        match &self.0 {
            Some(node) => node.height,
            None => 0,
        }
    }

    fn measured(mut node: Box<Node<K, V>>) -> Box<Node<K, V>> {
        let (left, right) = (node.left.height(), node.right.height());
        node.height = 1 + if left > right { left } else { right };
        node
    }

    fn turned_right(mut node: Box<Node<K, V>>) -> Box<Node<K, V>> {
        let Some(mut top) = node.left.0.take() else {
            return node;
        };
        node.left.0 = top.right.0.take();
        top.right.0 = Some(Tree::measured(node));
        Tree::measured(top)
    }

    fn turned_left(mut node: Box<Node<K, V>>) -> Box<Node<K, V>> {
        let Some(mut top) = node.right.0.take() else {
            return node;
        };
        node.right.0 = top.left.0.take();
        top.left.0 = Some(Tree::measured(node));
        Tree::measured(top)
    }

    fn balanced(mut node: Box<Node<K, V>>) -> Box<Node<K, V>> {
        let (left, right) = (node.left.height(), node.right.height());
        if left > right + 1 {
            if let Some(child) = node.left.0.take() {
                let leans_in = child.right.height() > child.left.height();
                node.left.0 = Some(if leans_in { Tree::turned_left(child) } else { child });
            }
            return Tree::turned_right(node);
        }
        if right > left + 1 {
            if let Some(child) = node.right.0.take() {
                let leans_in = child.left.height() > child.right.height();
                node.right.0 = Some(if leans_in { Tree::turned_right(child) } else { child });
            }
            return Tree::turned_left(node);
        }
        Tree::measured(node)
    }

    /// `merge` adds the value to one that the key already has.
    pub fn insert(&mut self, key: K, value: V, merge: fn(&mut V, V)) {
        let Some(mut node) = self.0.take() else {
            self.0 = Some(Box::new(Node { key, value, height: 1, left: Tree(None), right: Tree(None) }));
            return;
        };
        if key.is_before(&node.key) {
            node.left.insert(key, value, merge);
        } else if node.key.is_before(&key) {
            node.right.insert(key, value, merge);
        } else {
            merge(&mut node.value, value);
        }
        self.0 = Some(Tree::balanced(node));
    }

    /// In the order of the keys.
    pub fn each(&self, visit: &mut dyn FnMut(&K, &V)) {
        if let Some(node) = &self.0 {
            node.left.each(visit);
            visit(&node.key, &node.value);
            node.right.each(visit);
        }
    }
}
