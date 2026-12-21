// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A graph's nodes. Their lists lie one after another in two buffers.

ghost { from Rattle.recipes.specs.Graphs use Call, Values, built, call_of, call_on as call_on_ };
ghost { from Rattle.recipes.specs.Nodes use AreInside, call_in };
ghost { from Rattle.recipes.types use graph-Operation as Operation_, graph-Value as Value };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.List use List as Items, map };
ghost { from std.Option use some };

use crate::few::push_all;
use crate::form::Shape;
use crate::graph::{Operation, Value};
use std::marker::Model;

/// An operation that has no subject ignores it.
#[derive(Clone, Copy)]
pub struct Node<'a> {
    pub operation: Operation,
    pub subject: Value,
    pub inputs: &'a [Value],
    pub path: &'a [(u32, u32)],
}

#[derive(Clone, Copy)]
pub struct Span {
    start: usize,
    end: usize,
}

#[derive(Clone, Copy)]
pub struct Stored {
    operation: Operation,
    subject: Value,
    inputs: Span,
    path: Span,
}

#[derive(Drop)]
pub struct Nodes {
    stored: Vec<Stored>,
    inputs: Vec<Value>,
    paths: Vec<(u32, u32)>,
    ghost invariant: {
        AreInside (length inputs) (length paths) stored
    },
}

impl Model for Nodes {
    ghost Value = { Items Call };

    ghost Nodes = {
        λ stored inputs paths. map (call_in inputs paths) stored
    };
}

impl Nodes {
    pub fn new() -> Nodes
        ensures { result ≡ [] }
    {
        Nodes {
            stored: Vec::new(),
            inputs: Vec::new(),
            paths: Vec::new(),
        }
    }

    pub fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.stored.clear();
        self.inputs.clear();
        self.paths.clear();
    }

    pub fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        self.stored.len()
    }

    #[inline(always)]
    pub fn get(&self, index: usize) -> Node<'_>
        requires { index < length self.now }
        ensures { get_elem__ self.now index ≡ some (call_of result) }
    {
        let stored = &self.stored[index];
        Node {
            operation: stored.operation,
            subject: stored.subject,
            inputs: &self.inputs[stored.inputs.start..stored.inputs.end],
            path: &self.paths[stored.path.start..stored.path.end],
        }
    }

    /// Adds the nodes that give a value of this shape.
    #[inline(always)]
    pub fn build(&mut self, shape: Shape, node: Node<'_>) -> Value
        ensures {
            (old : Values)
            → old.nodes ≡ self.old
            → (record old { nodes = self.new }, result) ≡ built old shape (call_of node)
        }
    {
        match shape {
            Shape::Subject => node.subject,
            Shape::Plain(id) => Value::Plain(id),
            Shape::Node => self.add(node),
            Shape::Counted(count) => self.add_counted(node.operation, node.subject, count),
            // Only a step fills a slot, and none just copies. So this wraps it and unwraps it.
            Shape::Copied => {
                let wrapped = self.add_unary(Operation::MaybeUninit, node.subject);
                self.add_unary(Operation::ArgumentOf(0), wrapped)
            }
        }
    }

    fn add_counted(&mut self, operation: Operation, subject: Value, count: u64) -> Value
        ensures adds {
            self.new ≡ self.old
              ++ [ call_on_ (Operation_.Const count) (Value.Scalar 0) [] [] ]
              ++ [ call_on_ operation subject [ Value.Node (length self.old) ] [] ]
        }
        ensures is_last { result ≡ Value.Node (length self.old + 1) }
    {
        let number = self.add_unary(Operation::Const(count), Value::Scalar(0));
        self.add(Node {
            operation,
            subject,
            inputs: &[number],
            path: &[],
        })
    }

    pub fn add_unary(&mut self, operation: Operation, subject: Value) -> Value
        ensures adds { self.new ≡ self.old ++ [ call_on_ operation subject [] [] ] }
        ensures is_last { result ≡ Value.Node (length self.old) }
    {
        self.add(Node {
            operation,
            subject,
            inputs: &[],
            path: &[],
        })
    }

    #[inline(always)]
    fn add(&mut self, node: Node<'_>) -> Value
        ensures adds { self.new ≡ self.old ++ [ call_of node ] }
        ensures is_last { result ≡ Value.Node (length self.old) }
    {
        let index = self.stored.len();
        let inputs = append(&mut self.inputs, node.inputs);
        let path = append(&mut self.paths, node.path);
        self.stored.push(Stored {
            operation: node.operation,
            subject: node.subject,
            inputs,
            path,
        });
        Value::Node(index)
    }
}

#[inline(always)]
fn append<T: Copy>(all: &mut Vec<T>, more: &[T]) -> Span
    ensures items { all.new ≡ all.old ++ more.now }
    ensures span { (result.start ≡ length all.old) × (result.end ≡ length all.new) }
{
    let start = all.len();
    push_all(all, more);
    Span {
        start,
        end: all.len(),
    }
}
