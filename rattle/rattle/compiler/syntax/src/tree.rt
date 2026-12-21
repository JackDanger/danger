// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The packed tree: one array of 32-byte nodes, in which a node's children lie side by side.

ghost { from Rattle.base.specs.Text use Text };
ghost { from Rattle.syntax.specs.Input use Input };
ghost { from Rattle.syntax.specs.Internal.Cursor use is_piece };
ghost { from Rattle.syntax.specs.Internal.Entries use part_of };
ghost { from Rattle.syntax.specs.Internal.Meaning use last_tree, leaf_of, parent };
ghost {
  from Rattle.syntax.specs.Internal.Nodes use
    AreLinked, AreOrdered, Parts, are_pieces, has_pieces, stack_of, trees_of
};
ghost {
  from Rattle.syntax.specs.Internal.Spans use AllEndBy, AreNested, IsTidy, Pushes, Truncates
};

use crate::form::Form;
use crate::parser::tasks::Task;
use crate::pending::Pending;
use crate::token::TokenKind;
use base::Span;
use std::marker::Model;

#[derive(Clone, Copy)]
pub(crate) struct Node {
    pub(crate) form: Form,
    /// It is `End` unless the form is `Token`.
    pub(crate) token: TokenKind,
    /// Whether it is a token or an absent part. An empty list is no leaf.
    pub(crate) is_leaf: bool,
    pub(crate) start: u32,
    pub(crate) len: u32,
    pub(crate) first_child: usize,
    pub(crate) child_count: usize,
}

/// The parser's buffers, which can serve one body after another.
#[derive(Drop)]
pub struct Scratch {
    stack: Vec<Node>,
    nodes: Vec<Node>,
    pub(crate) tasks: Pending<Task>,
}

impl Scratch {
    pub fn new() -> Self {
        Scratch {
            stack: Vec::new(),
            nodes: Vec::new(),
            tasks: Pending::new(),
        }
    }

    pub(crate) fn give_back(&mut self, nodes: Vec<Node>) {
        self.nodes = nodes;
    }
}

/// Takes a buffer, with room for `capacity` nodes.
fn emptied(buffer: &mut Vec<Node>, capacity: usize) -> Vec<Node>
    ensures { result ≡ [] }
{
    let mut taken = std::mem::replace(buffer, Vec::new());
    taken.clear();
    taken.reserve(capacity);
    taken
}

/// Builds a tree from the leaves up. A node waits on the stack until it gets a parent.
#[derive(Drop)]
pub(crate) struct Builder {
    stack: Vec<Node>,
    nodes: Vec<Node>,
    ghost invariant: {
        AreLinked nodes stack × AreOrdered nodes
    },
}

impl Model for Builder {
    ghost Value = { Parts };

    ghost Builder = {
        λ stack nodes. record { stack = stack; nodes = nodes }
    };
}

impl Builder {
    pub(crate) fn new(capacity: usize, scratch: &mut Scratch) -> Self
        ensures stack { result.stack ≡ [] }
        ensures order { IsTidy result × ((at : _) → AllEndBy result.stack at) }
        ensures spans { (text : Text) → has_pieces text result ≡ true }
    {
        Builder {
            stack: emptied(&mut scratch.stack, 48),
            nodes: emptied(&mut scratch.nodes, capacity),
        }
    }

    pub(crate) fn stack_len(&self) -> usize
        ensures { result ≡ length self.now.stack }
    {
        self.stack.len()
    }

    #[inline(always)]
    pub(crate) fn push_leaf(&mut self, form: Form, token: TokenKind, span: Span)
        ensures len { length self.new.stack ≡ length self.old.stack + 1 }
        ensures order { Pushes (length self.old.stack) span self.old self.new }
        ensures spans {
            (text : Text)
            → has_pieces text self.old ≡ true
            → is_piece text span.start span.len ≡ true
            → has_pieces text self.new ≡ true
        }
        ensures trees {
            (input : Input)
            → stack_of input self.new
              ≡ stack_of input self.old
                ++ [ leaf_of form token (part_of input span.start span.len) ]
        }
    {
        let (start, len) = (span.start(), span.len());
        self.stack.push(Node {
            form,
            token,
            is_leaf: true,
            start,
            len,
            first_child: 0,
            child_count: 0,
        });
    }

    /// Gives a parent to the stack's nodes from `first` on.
    pub(crate) fn push_parent(&mut self, form: Form, first: usize, span: Span)
        requires { first ≤ length self.old.stack }
        ensures len { length self.new.stack ≡ first + 1 }
        ensures order { Pushes first span self.old self.new }
        ensures spans {
            (text : Text)
            → has_pieces text self.old ≡ true
            → is_piece text span.start span.len ≡ true
            → has_pieces text self.new ≡ true
        }
        ensures trees {
            (input : Input)
            → stack_of input self.new
              ≡ take first (stack_of input self.old)
                ++ [ parent form (drop first (stack_of input self.old)) ]
        }
    {
        let first_child = self.nodes.len();
        self.nodes.extend_from_slice(&self.stack[first..]);

        self.stack.truncate(first);
        self.stack.push(Node {
            form,
            token: TokenKind::End,
            is_leaf: false,
            start: span.start(),
            len: span.len(),
            first_child,
            child_count: self.nodes.len() - first_child,
        });
    }

    pub(crate) fn truncate(&mut self, len: usize)
        ensures len { length self.new.stack ≡ min len (length self.old.stack) }
        ensures order { Truncates len self.old self.new }
        ensures spans {
            (text : Text) → has_pieces text self.old ≡ true → has_pieces text self.new ≡ true
        }
        ensures trees {
            (input : Input) → stack_of input self.new ≡ take len (stack_of input self.old)
        }
    {
        self.stack.truncate(len);
    }

    /// The finished nodes, of which the last is the top of the stack.
    pub(crate) fn finish(self, scratch: &mut Scratch) -> Vec<Node>
        requires { 0 < length self.stack }
        ensures ordered { AreOrdered result × (0 < length result) }
        ensures order { IsTidy self → AreNested result }
        ensures spans {
            (text : Text) → has_pieces text self ≡ true → are_pieces text result ≡ true
        }
        ensures trees {
            (input : Input)
            → last_tree (trees_of input result) ≡ last_tree (stack_of input self)
        }
    {
        let Builder {
            mut stack,
            mut nodes,
        } = self;
        nodes.push(stack.pop().unwrap());
        scratch.stack = stack;
        nodes
    }
}
