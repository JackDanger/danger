// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items in a function's body, or in the value of a constant or a static.
//!
//! Each block that has items is a module with no name, which also sees the names around it. Its items
//! are hoisted when the crate resolves: each becomes a source of its own, as a macro's expansion does.
//! From then on it is like any private item, with a path such as `f::block-1::g`.
//!
//! Nothing outside the body can name one. It is in the interface only if an impl there leads to it.
//!
//! An item can't use the variables around it, or the functions that they hide.

use crate::Error;
use crate::collect::{Collector, bind};
use crate::error::Outcome;
use crate::macros::{Site, SiteKind};
use crate::names::{Namespace, Target};
use base::{ItemId, Span};
use expansion::Origins;
use std::collections::BTreeMap;
use syntax::{Body, Expr, File, Generic, GenericKind, InnerItem, Item, ItemKind, ParsedFile};
use types::{FullName, Visibility};

/// The blocks of one body that have items, in the order that they start.
#[derive(Drop)]
pub(crate) struct Blocks {
    modules: Vec<BlockModule>,
}

#[derive(Drop)]
struct BlockModule {
    span: Span,
    path: FullName,
    parent: ItemId,
}

impl Blocks {
    pub(crate) fn none() -> Self {
        Blocks {
            modules: Vec::new(),
        }
    }

    /// A block's path counts only the other blocks with items, so expanding a macro doesn't change it.
    pub(crate) fn new(function: &FullName, mut spans: Vec<Span>) -> Self {
        spans.sort_unstable_by_key(|span| span.start());

        let mut blocks = Blocks::none();
        for &span in &spans {
            let module = blocks.next_module(function, span);
            blocks.modules.push(module);
        }
        blocks
    }

    /// The module of the innermost block that has this position.
    pub(crate) fn at(&self, position: u32) -> Option<&FullName> {
        for module in self.modules.iter().rev() {
            if covers(module.span, position) {
                return Some(&module.path);
            }
        }
        None
    }

    fn next_module(&self, function: &FullName, span: Span) -> BlockModule {
        let (outer, parent) = match self.at(span.start()) {
            Some(path) => (path, path.id()),
            None => (function, parameter_module(function).id()),
        };

        let mut number = 1usize;
        for module in &self.modules {
            if module.parent == parent {
                number = number.saturating_add(1);
            }
        }
        BlockModule {
            span,
            path: outer.child(&format!("block-{number}")),
            parent,
        }
    }
}

pub(crate) fn covers(span: Span, position: u32) -> bool {
    span.start() <= position && position - span.start() < span.len()
}

/// This lies around a function's blocks, and keeps their items from using its generic parameters. It
/// binds each of those names to itself.
pub(crate) const PARAMETER_MODULE: &str = "block-0";

fn parameter_module(function: &FullName) -> FullName {
    function.child(PARAMETER_MODULE)
}

/// By where each starts.
pub(super) fn items_in_constants(file: &File<'_>) -> BTreeMap<u32, Span> {
    let mut spans = BTreeMap::new();
    for span in file.items_in_constants() {
        spans.insert(span.start(), span);
    }
    spans
}

/// A function's body and where that starts, if it has an item. A body that doesn't parse is reported when
/// it is checked.
pub(crate) fn body_with_items<'s>(item: Item<'s>) -> Option<(Body<'s>, u32)> {
    let ItemKind::Function(function) = item.kind() else {
        return None;
    };
    let written = function.body()?;
    if !written.may_have_items() {
        return None;
    }

    let body = syntax::parse_body_text(written, &mut syntax::Scratch::new()).ok()?;
    if body.items().is_empty() {
        None
    } else {
        Some((body, written.span().start()))
    }
}

/// `item` starts `offset` into a function, which starts at `origin`.
pub(crate) fn parse_hoisted(
    item: syntax::Input<'_>,
    origin: u32,
    offset: u32,
) -> Outcome<(ParsedFile, Origins)> {
    let start = origin.saturating_add(offset);
    let copy = crate::error::at(
        Span::new(start, 0),
        expansion::taken_out(item).map_err(Error::Macro),
    )?;

    let file = crate::error::at(
        Span::new(start, 0),
        syntax::parse_expansion(copy).map_err(Error::Syntax),
    )?;
    match file.file().errors().first().copied() {
        Some((span, error)) => Err((
            Span::new(start.saturating_add(span.start()), span.len()),
            Error::Syntax(error),
        )),
        None => Ok((file, Origins::after(offset))),
    }
}

impl<'a, 's> Collector<'a, 's> {
    /// Hoists the items in a function's body, or in the bodies of a trait or an impl.
    pub(crate) fn hoist_from(&mut self, module: ItemId, path: &FullName, item: Item<'s>) {
        let members = match item.kind() {
            ItemKind::Impl(it) => it.members(),
            ItemKind::Trait(it) => it.members(),
            _ => {
                if let Some((body, start)) = body_with_items(item) {
                    self.hoist(module, path, item, &body, start);
                }
                if let Some((_, value)) = self.value_with_items(item) {
                    self.hoist_value(module, path, item, value);
                }
                return;
            }
        };

        for index in 0..members.len() {
            self.hoist_from_member(module, path, item, members.element(index));
        }
    }

    fn hoist_from_member(
        &mut self,
        module: ItemId,
        owner_path: &FullName,
        owner: Item<'s>,
        member: Item<'s>,
    ) {
        if let Some((body, start)) = body_with_items(member)
            && let ItemKind::Function(function) = member.kind()
        {
            let path = owner_path.child(function.name().as_str());
            self.hoist(module, &path, member, &body, start);
            self.note_owner(&path, owner_path, owner);
        }
        if let Some((name, value)) = self.value_with_items(member) {
            let path = owner_path.child(name);
            self.hoist_value(module, &path, member, value);
            self.note_owner(&path, owner_path, owner);
        }
    }

    fn note_owner(&mut self, member: &FullName, owner_path: &FullName, owner: Item<'s>) {
        let module = parameter_module(member).id();
        self.hide_parameters(module, owner);
        if matches!(owner.kind(), ItemKind::Impl(_)) {
            self.found.in_impls.push((module, owner_path.id()));
        }
    }

    /// The name of a constant or a static, and its value.
    fn value_with_items(&self, item: Item<'s>) -> Option<(&'s str, Expr<'s>)> {
        match item.kind() {
            _ if self.in_constants.is_empty() || item.inner_items().is_empty() => None,
            ItemKind::Const { name, value, .. } | ItemKind::Static { name, value, .. } => Some((
                name.as_str(),
                value?,
            )),
            _ => None,
        }
    }

    fn hoist_value(&mut self, module: ItemId, path: &FullName, item: Item<'s>, value: Expr<'s>) {
        self.settle_items_in(value.span());
        self.hoist_all(
            module,
            path,
            item,
            value.blocks_with_items(),
            item.inner_items(),
            0,
        );
    }

    /// Notes that these are hoisted, or will be from an expansion.
    pub(super) fn settle_items_in(&mut self, outer: Span) {
        while let Some((&start, _)) = self.in_constants.range(outer.start()..).next()
            && start.saturating_sub(outer.start()) < outer.len()
        {
            self.in_constants.remove(&start);
        }
    }

    fn hoist(
        &mut self,
        module: ItemId,
        path: &FullName,
        function: Item<'s>,
        body: &Body<'s>,
        start: u32,
    ) {
        self.hoist_all(
            module,
            path,
            function,
            body.block().all_with_items(),
            body.items(),
            start,
        );
    }

    /// The spans of the blocks and the items count from `start`.
    fn hoist_all(
        &mut self,
        module: ItemId,
        path: &FullName,
        function: Item<'s>,
        blocks: Vec<Span>,
        items: Vec<InnerItem<'s>>,
        start: u32,
    ) {
        let outermost = parameter_module(path);
        self.add_block(&outermost, module);
        self.found
            .block_spans
            .push((outermost.id(), function.span()));
        self.hide_parameters(outermost.id(), function);

        let blocks = Blocks::new(path, blocks);
        for block in &blocks.modules {
            self.add_block(&block.path, block.parent);
            let span = Span::new(start.saturating_add(block.span.start()), block.span.len());
            self.found.block_spans.push((block.path.id(), span));
        }
        for item in items {
            let span = item.span();
            if let Some(block) = blocks.at(span.start()) {
                self.add_hoisted(
                    block,
                    function,
                    Span::new(start.saturating_add(span.start()), span.len()),
                    item.written(),
                );
            }
        }
    }

    fn add_block(&mut self, path: &FullName, parent: ItemId) {
        self.found.blocks.push((path.clone(), parent));
    }

    fn add_hoisted(
        &mut self,
        block: &FullName,
        function: Item<'s>,
        span: Span,
        input: syntax::Input<'s>,
    ) {
        self.found.sites.push(Site {
            file: self.file,
            source: self.source,
            module: block.clone(),
            item: function,
            span,
            input,
            kind: SiteKind::Hoisted {
                offset: span.start().saturating_sub(function.span().start()),
            },
        });
    }

    fn hide_parameters(&mut self, module: ItemId, item: Item<'s>) {
        let generics = match item.kind() {
            ItemKind::Function(it) => it.generics(),
            ItemKind::Impl(it) => it.generics(),
            ItemKind::Trait(it) => it.generics(),
            _ => return,
        };
        for index in 0..generics.len() {
            self.hide_parameter(module, generics.element(index));
        }
    }

    fn hide_parameter(&mut self, module: ItemId, generic: Generic<'s>) {
        let namespace = match generic.kind() {
            GenericKind::Lifetime { .. } | GenericKind::Level => return,
            GenericKind::Type { .. } => Namespace::Types,
            GenericKind::Const { .. } => Namespace::Values,
        };

        // The header reports a name that is repeated.
        let outcome = bind(
            &mut self.names,
            module,
            generic.name(),
            &[namespace],
            Target::Module(module),
            Visibility::Within(module),
        );
        if let Err((span, error)) = outcome
            && error == Error::IdCollision
        {
            let file = self.file;
            self.found
                .errors
                .push(crate::Diagnostic::new(file, span, error));
        }
    }
}
