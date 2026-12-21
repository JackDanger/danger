// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walks a tree in the order of its text, and cuts that text where the nodes start and end.

ghost { from Rattle.syntax.specs.Internal.Cursor use IsEdge };
ghost { from Rattle.syntax.specs.Internal.Reading use IsInside, end_of, text_around };
ghost { from Rattle.syntax.specs.Internal.Subtree use child_at, children_of, node_at };
ghost { from RattleLemmas.Options use IfSome };

use crate::input::Input;
use crate::pending::Pending;
use crate::scan;
use crate::token::TokenKind;
use crate::view::any::AnyNode;
use crate::view::items::BodyText;
use crate::view::{Body, File};
use std::marker::Model;

#[derive(Clone, Copy)]
pub enum Step<'t, 'a> {
    Enter {
        node: AnyNode<'t>,
        parent: AnyNode<'t>,
        written: Input<'a>,
    },
    Leave(AnyNode<'t>),
}

impl<'t> Step<'t, '_> {
    /// The function's body that it enters, if any.
    pub fn body(self) -> Option<BodyText<'t>> {
        match self {
            Step::Enter { node, parent, .. }
                if matches!(node.token(), TokenKind::OpenBrace | TokenKind::OpenBlock) =>
                parent.function_body(),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Entered<'a> {
    node: AnyNode<'a>,
    /// The first of its children that the reader hasn't passed.
    next: usize,
}

/// It passes over empty nodes. The text may outlive the tree.
#[derive(Drop)]
pub struct Reader<'t, 'a> {
    input: Input<'a>,
    entered: Pending<Entered<'t>>,
    /// How much of the text has been taken, where the last step led, and where the text ends.
    taken: usize,
    position: usize,
    end: usize,
    ghost invariant: {
        let text = input.text.now in
          (IsEdge text taken × IsEdge text position × IsEdge text end)
          × (taken ≤ position)
          × IsInside text position end entered
    },
}

impl<'t, 'a> Model for Reader<'t, 'a> {
    ghost Value = { ℕ };

    ghost Reader = {
        λ input entered taken position end. position
    };
}

impl<'t> AnyNode<'t> {
    /// It starts just inside this node, and has only this node's text.
    pub fn reader(self) -> Reader<'t, 't> {
        let (start, end) = ends(self);
        Reader::new(self, self.node().tree.input(), start, end)
    }

    /// The same, but it has all the text that was parsed.
    pub(super) fn reader_of_all(self) -> Reader<'t, 't> {
        Reader::of_all(self, self.node().tree.input())
    }
}

impl File<'_> {
    pub fn reader(&self) -> Reader<'_, '_> {
        self.root().reader_of_all()
    }
}

impl<'a> Body<'a> {
    pub fn reader(&self) -> Reader<'_, 'a> {
        Reader::of_all(AnyNode::new(self.tree.root()), self.input)
    }
}

impl<'t, 'a> Reader<'t, 'a> {
    fn of_all(root: AnyNode<'t>, input: Input<'a>) -> Self
        requires { input.text.now ≡ text_around root.node }
    {
        Reader::new(root, input, 0, input.as_str().len())
    }

    fn new(node: AnyNode<'t>, input: Input<'a>, taken: usize, end: usize) -> Self
        requires {
            (input.text.now ≡ text_around node.node)
            × (IsEdge input.text.now taken × IsEdge input.text.now end)
            × (taken ≤ (node_at node.node).start)
            × (end_of node.node ≤ end)
        }
    {
        let mut entered = Pending::new();
        entered.push(Entered { node, next: 0 });
        Reader {
            input,
            entered,
            taken,
            position: ends(node).0,
            end,
        }
    }

    /// Goes on to where the next node starts or ends.
    #[inline(always)]
    pub fn step(&mut self) -> Option<Step<'t, 'a>> {
        let Entered { node: parent, next } = self.entered.pop()?;
        let Some(index) = next_child(parent, next) else {
            self.position = ends(parent).1;
            return Some(Step::Leave(parent));
        };

        let node = parent.child(index);
        self.entered.push(Entered {
            node: parent,
            next: index + 1,
        });
        self.entered.push(Entered { node, next: 0 });

        let (start, end) = ends(node);
        self.position = start;
        let written = self.input.cut(start, end);
        Some(Step::Enter {
            node,
            parent,
            written,
        })
    }

    /// Goes straight to the end of the innermost node, which then has no `Leave`.
    pub fn pass(&mut self) {
        if let Some(inner) = self.entered.pop() {
            self.position = ends(inner.node).1;
        }
    }

    /// The text that it has gone past since the last call.
    pub fn take(&mut self) -> Input<'a> {
        let text = self.input.cut(self.taken, self.position);
        self.taken = self.position;
        text
    }

    /// The text that hasn't been taken.
    pub fn rest(&self) -> Input<'a> {
        self.input.cut(self.taken, self.end)
    }

    /// Takes the first token that it has gone past, if there is one, and the space before that.
    /// So `>>` and `&&` are split where the parser split them.
    pub fn take_token(&mut self) -> Option<Lexeme<'a>> {
        let text = self.input.cut(self.taken, self.position).as_str();
        let (start, kind, end) = scan::next_token(text);
        if kind == TokenKind::End {
            return None;
        }

        self.taken += end;
        Some(Lexeme {
            kind,
            trivia: scan::part(text, 0, start),
            text: scan::part(text, start, end),
        })
    }
}

#[derive(Clone, Copy)]
pub struct Lexeme<'a> {
    pub kind: TokenKind,
    /// The space and comments before it.
    pub trivia: &'a str,
    pub text: &'a str,
}

fn ends(node: AnyNode<'_>) -> (usize, usize)
    ensures is { result ≡ ((node_at node.node).start, end_of node.node) }
    ensures edges {
        IsEdge (text_around node.node) result.0
        × IsEdge (text_around node.node) result.1
    }
{
    let packed = node.node().node();
    let start = packed.start as usize;
    (start, start + packed.len as usize)
}

/// The first one from `first` on that isn't empty.
fn next_child(parent: AnyNode<'_>, first: usize) -> Option<usize>
    ensures {
        IfSome result (λ index.
          (first ≤ index)
          × (index + 1 < 2 ^ 64)
          × (index < length (children_of parent.node))
          × (index < (node_at parent.node).child_count)
          × (0 < (node_at (child_at parent.node index)).len))
    }
{
    for index in first..parent.child_count() {
        let (start, end) = ends(parent.child(index));
        if start < end {
            return Some(index);
        }
    }
    None
}
