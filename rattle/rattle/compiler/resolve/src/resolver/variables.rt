// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item in a body can't use the variables around it. Such a name is usually just unknown there. This
//! finds the few that hide a function, which the item can't reach by that name either.

use super::Place;
use crate::Definitions;
use crate::collect::blocks::{Blocks, PARAMETER_MODULE, body_with_items};
use crate::names::{Namespace, Position};
use base::{ItemId, Name, Span};
use syntax::{AnyNode, Form, Ident, Nonterminal, Reader, Step};
use types::Sort;

/// A variable that is in scope around an item, and hides a function.
#[derive(Drop, PartialEq)]
pub(crate) struct OuterVariable {
    item: ItemId,
    name: Name,
    /// The innermost module around its pattern. It hides that module's items too.
    block: ItemId,
}

/// Any variable that hides a function, in a body that has items.
#[derive(Drop)]
struct Hider {
    name: Name,
    block: ItemId,
    file: usize,
    reach: Reach,
}

/// Where a variable is in scope.
#[derive(Clone, Copy)]
struct Reach {
    start: u32,
    end: u32,
}

impl Definitions {
    /// Whether a lone name in this module of an item's body leads to a variable from outside the item.
    pub(crate) fn is_outer_variable(&self, item: ItemId, module: ItemId, name: Ident<'_>) -> bool {
        for it in &self.outer_variables {
            if it.item == item
                && it.name.as_str() == name.as_str()
                && name.origin().mark() == 0
                && self.is_sought_in(it.block, module, name.as_str())
            {
                return true;
            }
        }
        false
    }

    /// Whether the search for a name that starts in `module` gets as far out as `block`.
    fn is_sought_in(&self, block: ItemId, mut module: ItemId, name: &str) -> bool {
        let names = self.names();
        while module != block
            && matches!(names.member(module, name, Namespace::Values), Ok(None))
            && let Some(outer) = names.around_block(module)
        {
            module = outer;
        }
        module == block
    }
}

pub(super) fn outer_variables(
    definitions: &Definitions,
    places: &[Place<'_>],
) -> Vec<OuterVariable> {
    let (names, mut hiders, mut found) = (definitions.names(), Vec::new(), Vec::new());
    if !places.iter().any(|place| names.is_block(place.module)) {
        return found;
    }

    for place in places {
        if names.is_block(place.id.child(PARAMETER_MODULE)) {
            add_hiders(definitions, place, &mut hiders);
        }
    }
    for place in places {
        if names.is_block(place.module) {
            add_hidden(definitions, hiders.as_slice(), place, &mut found);
        }
    }
    found
}

fn add_hidden(
    definitions: &Definitions,
    hiders: &[Hider],
    place: &Place<'_>,
    found: &mut Vec<OuterVariable>,
) {
    for hider in hiders {
        if may_name(definitions, place, hider) {
            found.push(OuterVariable {
                item: place.id,
                name: hider.name.clone(),
                block: hider.block,
            });
        }
    }
}

fn may_name(definitions: &Definitions, place: &Place<'_>, hider: &Hider) -> bool {
    let position = Position::new(place.file, place.item.span());
    let Some(offset) = definitions.names().offset_in(hider.file, position) else {
        return false;
    };
    if offset < hider.reach.start || offset >= hider.reach.end {
        return false;
    }
    place.item.written().as_str().contains(hider.name.as_str())
}

fn add_hiders(definitions: &Definitions, place: &Place<'_>, hiders: &mut Vec<Hider>) {
    let (Some(header), start) = (
        definitions.items().find(place.id),
        place.item.span().start(),
    ) else {
        return;
    };

    // This has a function's parameters, or a constant's value.
    let written = place.item.written();
    if let Ok(piece) = &syntax::parse_piece(Nonterminal::Item, written) {
        let text = Text {
            place,
            start,
            blocks: Blocks::new(header.path(), place.item.blocks_with_items()),
            blocks_start: 0,
        };
        text.add_hiders(definitions, &mut piece.reader(), hiders);
    }
    if let Some((body, start)) = &body_with_items(place.item) {
        let text = Text {
            place,
            start: *start,
            blocks: Blocks::new(header.path(), body.block().all_with_items()),
            blocks_start: *start,
        };
        text.add_hiders(definitions, &mut body.reader(), hiders);
    }
}

/// A part of an item that is parsed alone.
#[derive(Drop)]
struct Text<'p, 's> {
    place: &'p Place<'s>,
    /// Where in the file its nodes' spans count from.
    start: u32,
    blocks: Blocks,
    /// The same for its blocks.
    blocks_start: u32,
}

impl Text<'_, '_> {
    fn add_hiders(
        &self,
        definitions: &Definitions,
        reader: &mut Reader<'_, '_>,
        hiders: &mut Vec<Hider>,
    ) {
        if let Some(Step::Enter { parent, .. }) = reader.step() {
            for &(name, reach) in &bindings(parent) {
                hiders.extend(self.hider(definitions, name, reach));
            }
        }
    }

    /// A name that a macro wrote is left out, since an item's marks may be other than those around it.
    fn hider(&self, definitions: &Definitions, span: Span, reach: Reach) -> Option<Hider> {
        let (item, position) = (self.place.item, self.start.checked_add(span.start())?);
        let offset = position.checked_sub(item.span().start())?;
        let name = item
            .written()
            .as_str()
            .get(offset as usize..offset as usize + span.len() as usize)?;
        let block = match self.blocks.at(position.checked_sub(self.blocks_start)?) {
            Some(path) => path.id(),
            None => self.place.id.child(PARAMETER_MODULE),
        };

        let hidden = definitions
            .names()
            .first(block, name, Namespace::Values)
            .ok()?;
        if !definitions.items().has(hidden.id(), Sort::Function)
            || item.written().origin_at(offset).mark() != 0
        {
            return None;
        }
        Some(Hider {
            name: Name::new(name),
            block,
            file: self.place.file.index,
            reach: Reach {
                start: self.start.saturating_add(reach.start),
                end: self
                    .start
                    .saturating_add(reach.end)
                    .min(end_of(item.span())),
            },
        })
    }
}

/// Each name in a pattern that may be a new variable.
fn bindings(root: AnyNode<'_>) -> Vec<(Span, Reach)> {
    let everywhere = Reach {
        start: 0,
        end: u32::MAX,
    };
    let (mut found, mut pending) = (Vec::new(), vec![(root, everywhere, false)]);
    while let Some((node, outer, is_pattern)) = pending.pop() {
        let (form, children, reach) = (node.form(), node.children(), reach_in(node, outer));
        if is_pattern && form == Form::Token {
            found.push((node.span(), reach));
        }
        for index in 0..children.len() {
            let binds = (is_pattern && form == Form::List) || has_pattern_at(form, index);
            pending.push((children.element(index), reach, binds));
        }
    }
    found
}

/// Whether that child is a pattern, a list of them or a binding's name.
fn has_pattern_at(form: Form, index: usize) -> bool {
    match form {
        Form::AtPattern | Form::OrPattern | Form::SlicePattern | Form::TuplePattern => true,
        Form::Arm | Form::Let | Form::LetStatement | Form::Parameter => index == 0,
        Form::FieldPattern
        | Form::For
        | Form::ReferencePattern
        | Form::StructPattern
        | Form::VariantPattern => index == 1,
        Form::Binding => index == 3,
        _ => false,
    }
}

/// That of a pattern in this node, given that of one beside it.
fn reach_in(node: AnyNode<'_>, outer: Reach) -> Reach {
    let span = node.span();
    let (start, end) = match node.form() {
        Form::Arm | Form::Block | Form::Closure | Form::While => (span.start(), end_of(span)),
        Form::If => (span.start(), end_of(child_span(node, 1))),
        Form::For => (child_span(node, 3).start(), end_of(span)),
        Form::Let | Form::LetStatement => (end_of(span), outer.end),
        _ => return outer,
    };
    Reach { start, end }
}

fn child_span(node: AnyNode<'_>, index: usize) -> Span {
    node.children().get(index).unwrap_or(node).span()
}

fn end_of(span: Span) -> u32 {
    span.start().saturating_add(span.len())
}
