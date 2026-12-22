// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A view of any node, for searching a tree from the top.

ghost { from Rattle.syntax.specs.Internal.Meaning use child };
ghost {
  from Rattle.syntax.specs.Internal.Subtree use
    IsSource, Plays, can_play, child_at, children_of, node_at, tree_at
};
ghost { from Rattle.syntax.specs.Internal.Tree use Role, Shape, form_in, kind_in, text_in };

use crate::form::Form;
use crate::token::TokenKind;
use crate::view::items::{Attribute, BodyText};
use crate::view::types::Path;
use crate::view::{HasRole, List, Subtree, Term, View};
use base::Span;

#[derive(Clone, Copy)]
pub struct AnyNode<'a> {
    node: Subtree<'a>,
    ghost is_sound: { can_play node Role.whole ≡ true },
}

impl HasRole for AnyNode<'_> {
    ghost role = { Role.whole };
}

impl<'a> View<'a> for AnyNode<'a> {
    ghost shape = { Shape.kind };

    ghost denotes = { λ it. kind_in (tree_at it.node) };

    fn of(node: Subtree<'a>) -> Self {
        AnyNode::new(node)
    }
}

impl<'a> AnyNode<'a> {
    #[inline(always)]
    pub(super) fn new(node: Subtree<'a>) -> Self
        requires { Plays node Role.whole }
        ensures { result.node ≡ node }
    {
        AnyNode { node }
    }

    #[inline(always)]
    pub(super) fn node(self) -> Subtree<'a>
        ensures { (result ≡ self.node) × Plays result Role.whole }
    {
        self.node
    }

    pub fn form(self) -> Form
        ensures { result ≡ form_in (tree_at self.node) }
    {
        self.node().form()
    }

    pub fn token(self) -> TokenKind
        ensures { result ≡ kind_in (tree_at self.node) }
    {
        self.node().token()
    }

    pub fn span(self) -> Span {
        self.node().span()
    }

    pub(super) fn bytes(self) -> &'a [u8]
        ensures { result.now ≡ text_in (tree_at self.node) }
    {
        self.node().bytes()
    }

    pub(super) fn is_source(self) -> bool
        ensures { result ≡ true → IsSource (tree_at self.node) }
    {
        self.node().is_source()
    }

    pub fn children(self) -> List<'a, AnyNode<'a>> {
        View::of(self.node())
    }

    pub(super) fn child_count(self) -> usize
        ensures {
            (result ≡ length (children_of self.node))
            × (result ≡ (node_at self.node).child_count)
        }
    {
        self.node().children().1
    }

    pub(super) fn child(self, index: usize) -> AnyNode<'a>
        requires { index < length (children_of self.node) }
        ensures {
            (tree_at result.node ≡ child (children_of self.node) index)
            × (result.node ≡ child_at self.node index)
        }
    {
        AnyNode::new(self.node().child(index))
    }

    /// This node and those below it, in source order, with whether each stands as a statement.
    /// It doesn't look inside a macro's call.
    pub(super) fn descendants(self, enters_modules: bool) -> Vec<(AnyNode<'a>, bool)> {
        let mut found = Vec::with_capacity(2 * limits::USUAL_TASKS);
        let mut pending = Vec::with_capacity(limits::USUAL_TASKS);
        pending.push((self, false));
        // No node is met twice.
        for _ in 0..self.node.tree.nodes.len() {
            let Some((node, is_statement)) = pending.pop() else {
                break;
            };
            found.push((node, is_statement));

            let form = node.form();
            if node.macro_call().is_none() && (enters_modules || form != Form::Module) {
                let children = node.children();
                for index in (0..children.len()).rev() {
                    pending.push((
                        children.element(index),
                        matches!(form, Form::Block | Form::Statement),
                    ));
                }
            }
        }
        found
    }

    /// The path, and the arguments without their brackets.
    pub(super) fn macro_call(self) -> Option<(Path<'a>, Term<'a>)> {
        let node = self.node();
        match node.form() {
            Form::Macro | Form::MacroItem | Form::MacroPattern | Form::MacroType => Some((
                node.get(0),
                node.get(1),
            )),
            _ => None,
        }
    }

    pub(super) fn attribute(self) -> Option<Attribute<'a>> {
        let node = self.node();
        match node.form() {
            Form::Attribute => Some(View::of(node)),
            _ => None,
        }
    }

    pub fn function_body(self) -> Option<BodyText<'a>> {
        let node = self.node();
        match node.form() {
            Form::Function => node.get(7),
            _ => None,
        }
    }
}
