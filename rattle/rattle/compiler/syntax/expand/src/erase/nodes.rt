// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding a text's nodes by their positions, even in the bodies and items that the parser skips.

use super::{Errors, Stretch, Text};
use crate::Error;
use base::Span;
use syntax::{AnyNode, Form, Nonterminal, Reader, Step, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Node {
    pub(super) form: Form,
    pub(super) parent: Form,
    pub(super) text: Stretch,
    /// Whether it is a function of a module, outside any body.
    pub(super) can_be_test: bool,
    /// An outer node's is less than an inner one's.
    order: usize,
}

#[derive(Drop)]
pub(super) struct Found {
    /// By where they start, and then from the outermost.
    pub(super) nodes: Vec<Node>,
    pub(super) errors: Errors,
    skipped: Vec<(Stretch, Nonterminal)>,
    /// Up to here no item is directly in a module.
    nested_to: usize,
}

impl Found {
    /// The nodes that overlap one of these, which are in order. It doesn't look inside attributes.
    pub(super) fn touching(text: Text<'_>, wanted: &[Stretch]) -> Self {
        let mut found = Found {
            nodes: Vec::new(),
            errors: Vec::new(),
            skipped: vec![(
                Stretch {
                    start: 0,
                    end: text.len()
                },
                text.nonterminal
            )],
            nested_to: 0,
        };
        while let Some((part, nonterminal)) = found.skipped.pop() {
            if let Err(error) = found.parse(text, part, nonterminal, wanted) {
                found.errors.push(error);
            }
            found.nested_to = usize::MAX;
        }
        found.nodes.sort_by_key(|it| (it.text.start, it.order));
        found
    }

    fn parse(
        &mut self,
        text: Text<'_>,
        part: Stretch,
        nonterminal: Nonterminal,
        wanted: &[Stretch],
    ) -> Result<(), (Span, Error)> {
        let input = text.part(part).map_err(|error| (part.span(), error))?;
        let piece = match syntax::parse_piece(nonterminal, input) {
            Ok(piece) => piece,
            Err((span, error)) => {
                return Err((
                    stretch_of(span).shifted(part.start).span(),
                    Error::Syntax(error),
                ));
            }
        };
        if input.kind_after(piece.end() as usize) != TokenKind::End {
            let extra = Stretch::one(text.next_token(
                part.start.saturating_add(piece.end() as usize),
            ));
            return Err((
                extra.span(),
                Error::Syntax(syntax::Error::Expected(TokenKind::End)),
            ));
        }

        self.read(&mut piece.reader(), part.start, wanted);
        Ok(())
    }

    fn read(&mut self, reader: &mut Reader<'_, '_>, origin: usize, wanted: &[Stretch]) {
        while let Some(step) = reader.step() {
            if let Step::Enter { node, parent, .. } = step {
                let text = stretch_of(node.span()).shifted(origin);
                if !overlaps(wanted, text)
                    || !self.add(node, parent.form(), text, step.body().is_some())
                {
                    reader.pass();
                }
            }
        }
    }

    /// Says whether to go on into the node.
    fn add(&mut self, node: AnyNode<'_>, parent: Form, text: Stretch, is_body: bool) -> bool {
        let (form, order) = (node.form(), self.nodes.len());
        let can_be_test = text.start >= self.nested_to && last_form(node) == Some(Form::Function);
        self.nodes.push(Node {
            form,
            parent,
            text,
            can_be_test,
            order,
        });

        match form {
            _ if is_body => self.skipped.push((text, Nonterminal::Block)),
            // Its end was only a guess, so it has to parse as exactly one item.
            Form::ItemStatement => self.skipped.push((text, Nonterminal::Item)),
            Form::Attribute => {}
            Form::Extern | Form::Impl | Form::Trait => {
                self.nested_to = self.nested_to.max(text.end);
                return true;
            }
            _ => return true,
        }
        false
    }
}

fn last_form(node: AnyNode<'_>) -> Option<Form> {
    let children = node.children();
    Some(children.get(children.len().checked_sub(1)?)?.form())
}

fn stretch_of(span: Span) -> Stretch {
    Stretch {
        start: 0,
        end: span.len() as usize,
    }
    .shifted(span.start() as usize)
}

fn overlaps(sorted: &[Stretch], text: Stretch) -> bool {
    let (mut low, mut high) = (0, sorted.len());
    while low < high {
        let middle = low + (high - low) / 2;
        match sorted.get(middle) {
            Some(it) if it.end <= text.start => low = middle + 1,
            Some(it) if it.start < text.end => return true,
            _ => high = middle,
        }
    }
    false
}
