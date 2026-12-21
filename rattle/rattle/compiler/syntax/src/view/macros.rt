// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an expander needs to know of a text.

ghost { from Rattle.syntax.specs.Input use has_token };
ghost { from Rattle.syntax.specs.Internal.Subtree use HasWholeRoot };
ghost { from RattleLemmas.Options use IfSome };

use crate::form::Form;
use crate::glance::may_have_antt_in;
use crate::input::{Input, TokenBuf};
use crate::tokens::{Fragment, Origin};
use crate::tree::Scratch;
use crate::view::any::AnyNode;
use crate::view::blocks::InnerItem;
use crate::view::items::{Attribute, BodyText, Item};
use crate::view::reader::{Reader, Step};
use crate::view::types::Path;
use crate::view::{Body, File, Ident, Subtree, Term, Tree, View};
use base::Span;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Nonterminal {
    Alternative,
    Block,
    BlockLike,
    Expression,
    Item,
    Items,
    Meta,
    Path,
    Pattern,
    Statements,
    Type,
    Visibility,
}

#[derive(Clone, Copy)]
pub struct Call<'a> {
    /// What it has to expand to.
    pub position: Nonterminal,
    pub span: Span,
    pub path: Path<'a>,
    pub arguments: Input<'a>,
    /// The text since the last call, its own text, and all that follows.
    pub before: Input<'a>,
    pub written: Input<'a>,
    pub after: Input<'a>,
}

#[derive(Drop)]
pub struct Piece<'a> {
    pub(crate) tree: Tree<'a>,
    pub(crate) end: u32,
    ghost is_sound: { HasWholeRoot tree },
}

impl Piece<'_> {
    pub fn root(&self) -> AnyNode<'_> {
        AnyNode::of(self.tree.root())
    }

    pub fn end(&self) -> u32
        ensures { result ≡ self.now.end }
    {
        self.end
    }

    pub fn reader(&self) -> Reader<'_, '_> {
        self.root().reader_of_all()
    }

    pub fn calls(&self) -> Vec<Call<'_>> {
        if has_calls(&self.tree) {
            calls_in(&mut self.root().reader_of_all(), &self.tree)
        } else {
            Vec::new()
        }
    }

    /// Whether it has an item as a statement. This doesn't look into functions' bodies.
    pub fn has_item_statement(&self) -> bool {
        find_item_statement(&self.tree).is_some()
    }

    /// The parts of its text that lie around its ghost fields.
    pub fn without_ghost_fields(&self) -> Vec<Input<'_>> {
        let (mut reader, mut parts) = (self.root().reader_of_all(), Vec::new());
        for _ in 0..step_count(&self.tree) {
            match reader.step() {
                Some(Step::Enter { node, .. }) if node.form() == Form::GhostField => {
                    parts.push(reader.take());
                    reader.pass();
                    reader.take();
                }
                Some(_) => {}
                None => break,
            }
        }
        parts.push(reader.rest());
        parts
    }

    /// This looks into functions' bodies too. It can overlook a `#[partial]` that no macro wrote.
    pub fn has_contract(&self, allows_partial: bool) -> bool {
        for (node, _) in self.nodes_if_any_item() {
            if changes_contracts(node, allows_partial) {
                return true;
            }
        }
        has_antt_text(&self.tree)
    }

    /// Most pieces have no item and no attribute, and looking for one is faster than listing the nodes.
    pub(super) fn nodes_if_any_item(&self) -> Vec<(AnyNode<'_>, bool)> {
        for index in 0..self.tree.nodes.len() {
            if matches!(
                self.tree.nodes[index].form,
                Form::Attribute | Form::Function | Form::ItemStatement
            ) {
                return self.root().descendants(true);
            }
        }
        Vec::new()
    }
}

impl File<'_> {
    pub fn input(&self) -> Input<'_> {
        self.tree.input()
    }

    /// Where its clauses, its ghost code and its level parameters are, outside the bodies.
    pub fn antt_spans(&self) -> Vec<Span> {
        antt_spans(&self.tree)
    }

    /// The items in blocks outside the bodies.
    pub fn items_in_constants(&self) -> Vec<Span> {
        let mut spans = Vec::new();
        for index in 0..self.tree.nodes.len() {
            let node = self.tree.nodes[index];
            if node.form == Form::ItemStatement {
                spans.push(Span::new(node.start, node.len));
            }
        }
        spans
    }

    /// Whether there is a call outside the bodies.
    pub fn has_calls(&self) -> bool {
        has_calls(&self.tree)
    }
}

impl Body<'_> {
    /// Where its clauses and its ghost code are, outside its items.
    pub fn antt_spans(&self) -> Vec<Span> {
        antt_spans(&self.tree)
    }

    pub fn has_calls(&self) -> bool {
        has_calls(&self.tree)
    }

    pub fn calls(&self) -> Vec<Call<'_>> {
        if self.has_calls() {
            calls_in(&mut self.root().reader_of_all(), &self.tree)
        } else {
            Vec::new()
        }
    }
}

impl<'a> Item<'a> {
    /// It leaves out those in bodies and in modules. The item may be a call itself.
    pub fn calls(self) -> Vec<Call<'a>> {
        let item = AnyNode::of(self.node());
        let (mut reader, mut calls) = (item.reader(), Vec::new());
        if let Some(call) = take_call(&mut reader, item, false) {
            calls.push(call);
            return calls;
        }
        calls_in(&mut reader, self.node().tree)
    }

    /// If it is a function with a body, what precedes the body, and the body. The name is a piece of
    /// its own there, which shows that there is a token.
    pub fn header_and_body(self) -> Option<(TokenBuf, BodyText<'a>)>
        ensures { IfSome result λ it. has_token it.0 ≡ true }
    {
        let function = self.declaration();
        let body: Option<BodyText<'a>> = match function.form() {
            Form::Function => function.get(7),
            _ => return None,
        };
        let body = body?;

        let (mut reader, mut header) = (AnyNode::of(self.node()).reader(), TokenBuf::new());
        let name = function.child(1);
        header.append(take_until(&mut reader, name));
        reader.pass();
        reader.take();
        header.append(name.input());
        header.append(take_until(&mut reader, function.child(7)));
        Some((header, body))
    }

    /// The items in its blocks. It leaves out those in bodies and in modules.
    pub fn inner_items(self) -> Vec<InnerItem<'a>> {
        let mut items = Vec::new();
        for (node, _) in AnyNode::of(self.node()).descendants(false) {
            if node.form() == Form::ItemStatement {
                items.push(InnerItem::of(node));
            }
        }
        items
    }

    /// From its first attribute to its end.
    pub fn written(self) -> Input<'a> {
        self.node().written()
    }
}

impl Attribute<'_> {
    pub fn span(self) -> Span {
        self.span
    }

    pub fn changes_contracts(self) -> bool {
        is_contract_attribute(self.name().as_str())
    }
}

/// Only proofs read the attributes with these names.
#[inline(always)]
pub fn is_contract_attribute(name: &str) -> bool {
    matches!(name, "never_panics" | "partial" | "total" | "unconfined")
}

impl Ident<'_> {
    #[inline(always)]
    pub fn origin(self) -> Origin {
        self.node().tree.input().origin_at(self.span().start())
    }

    /// Whether a macro took just this name as a path, an expression or a type, so that it is no binding.
    pub fn is_path_fragment(self) -> bool {
        matches!(
            self.node().tree.input().fragment_at(self.span().start()),
            Some(Fragment::Path | Fragment::Expr | Fragment::Ty)
        )
    }
}

impl<'a> Term<'a> {
    ghost { from Rattle.syntax.specs.Views use between_braces, term_of };

    /// A macro's rules or arguments, without their brackets.
    pub fn input(self) -> Input<'a>
        ensures { result.text.now ≡ between_braces (term_of self) }
    {
        self.node().input().part_spelled(1, self.as_str())
    }
}

#[inline]
fn position_of(form: Form) -> Option<Nonterminal> {
    match form {
        Form::Macro => Some(Nonterminal::Expression),
        Form::MacroItem => Some(Nonterminal::Items),
        Form::MacroPattern => Some(Nonterminal::Pattern),
        Form::MacroType => Some(Nonterminal::Type),
        _ => None,
    }
}

/// A reader enters and leaves each node at most once.
fn step_count(tree: &Tree<'_>) -> usize {
    tree.nodes.len() * 2
}

/// In the order of the text.
fn calls_in<'a>(reader: &mut Reader<'a, 'a>, tree: &Tree<'_>) -> Vec<Call<'a>> {
    let mut calls = Vec::new();
    for _ in 0..step_count(tree) {
        match reader.step() {
            Some(Step::Enter { node, .. }) if node.form() == Form::Module => reader.pass(),
            Some(Step::Enter { node, parent, .. }) => {
                let is_statement = matches!(parent.form(), Form::Block | Form::Statement);
                if let Some(call) = take_call(reader, node, is_statement) {
                    calls.push(call);
                }
            }
            Some(Step::Leave(_)) => {}
            None => break,
        }
    }
    calls
}

/// Enters the node, and takes the text before it.
fn take_until<'a>(reader: &mut Reader<'a, 'a>, target: Subtree<'_>) -> Input<'a> {
    for _ in 0..step_count(target.tree) {
        match reader.step() {
            Some(Step::Enter { node, .. }) if node.node().index == target.index => break,
            Some(_) => {}
            None => break,
        }
    }
    reader.take()
}

/// Passes the node that the reader has just entered, if it is a call.
#[inline(always)]
fn take_call<'a>(
    reader: &mut Reader<'a, 'a>,
    node: AnyNode<'a>,
    is_statement: bool,
) -> Option<Call<'a>> {
    let position = position_of(node.form())?;
    let (path, arguments) = node.macro_call()?;

    let before = reader.take();
    reader.pass();
    let written = reader.take();
    Some(Call {
        position: if is_statement {
            Nonterminal::Statements
        } else {
            position
        },
        span: node.span(),
        path,
        arguments: arguments.input(),
        before,
        written,
        after: reader.rest(),
    })
}

fn has_calls(tree: &Tree<'_>) -> bool {
    for index in 0..tree.nodes.len() {
        if position_of(tree.nodes[index].form).is_some() {
            return true;
        }
    }
    false
}

fn is_antt_text(form: Form) -> bool {
    matches!(
        form,
        Form::Clause | Form::Ghost | Form::GhostField | Form::GhostMacro | Form::GhostUse
    )
}

/// `may_have_antt` has to know each of these that can be outside an item.
fn antt_spans(tree: &Tree<'_>) -> Vec<Span> {
    let mut spans = Vec::new();
    for index in 0..tree.nodes.len() {
        let node = tree.nodes[index];
        if is_antt_text(node.form) || node.form == Form::LevelParameter {
            spans.push(Span::new(node.start, node.len));
        }
    }
    spans
}

fn find_item_statement(tree: &Tree<'_>) -> Option<Span> {
    for index in 0..tree.nodes.len() {
        let node = tree.nodes[index];
        if node.form == Form::ItemStatement {
            return Some(Span::new(node.start, node.len));
        }
    }
    None
}

fn has_antt_text(tree: &Tree<'_>) -> bool {
    for index in 0..tree.nodes.len() {
        if is_antt_text(tree.nodes[index].form) {
            return true;
        }
    }
    false
}

fn changes_contracts(node: AnyNode<'_>, allows_partial: bool) -> bool {
    if let Some(attribute) = node.attribute() {
        let name = attribute.name();
        let is_partial = name.as_str() == "partial" && name.origin() == Origin::Source;
        return attribute.changes_contracts() && !(allows_partial && is_partial);
    }
    matches!(node.function_body(), Some(body) if has_contract_inside(body))
}

fn has_contract_inside(body: BodyText<'_>) -> bool {
    if !may_have_antt_in(body.input()) {
        return false;
    }
    match crate::parse_body_text(body, &mut Scratch::new()) {
        Ok(parsed) => has_antt_text(&parsed.tree),
        Err((_, error)) => error == crate::Error::AnttInMacro,
    }
}
